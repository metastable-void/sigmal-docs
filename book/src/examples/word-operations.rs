#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Eq,
    Lt,
}

impl Op {
    pub(crate) const ALL: [Self; 10] = [
        Self::Add, Self::Sub, Self::Mul, Self::And, Self::Or,
        Self::Xor, Self::Shl, Self::Shr, Self::Eq, Self::Lt,
    ];

    pub(crate) fn field(self) -> &'static str {
        match self {
            Self::Add => "wrapAdd",
            Self::Sub => "wrapSub",
            Self::Mul => "wrapMul",
            Self::And => "bitAnd",
            Self::Or => "bitOr",
            Self::Xor => "bitXor",
            Self::Shl => "shiftLeft",
            Self::Shr => "shiftRight",
            Self::Eq => "eq",
            Self::Lt => "lt",
        }
    }

    pub(crate) fn spelling(self, word: &str) -> (&'static str, &str) {
        let prefix = match self {
            Self::Eq if word.starts_with('U') => "eqWord",
            Self::Lt if word.starts_with('U') => "ltWord",
            _ => self.field(),
        };
        let suffix = match word {
            "U32" => "",
            _ => word.strip_prefix('U').unwrap_or(word),
        };
        (prefix, suffix)
    }
}

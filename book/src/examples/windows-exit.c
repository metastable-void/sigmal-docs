/* SPDX-License-Identifier: CC0-1.0 */
__declspec(dllimport) __declspec(noreturn) void __stdcall ExitProcess(unsigned int status);
extern unsigned int answer(void);

__declspec(noreturn) void __stdcall sigmal_entry(void) {
    ExitProcess(answer());
}

# #h-297e88afcd95c295 二元三次型 Hessian 的三个计算

教材来源为 Git 修订 `488e2af52aa0e342141faec5b8a74840a212cb25` 的 `books/invariant-theory/17_binary_cubic_brackets_discriminant_and_null_fiber.md` 第 72–76 行与 `books/invariant-theory/SOLUTIONS.md` 第 855–859 行。原题 ID 为 `ch17-ex03`，原解 ID 为 `ch17-ex03-answer`。

习题 #h-8d8833d9c0d88737（二元三次型的 Hessian）。计算 $f=x^3+y^3$ 的归一化 Hessian $K_f$ 及二次判别式，与原三次型的判别式比较。比较双根型 $x^2y$ 与三重根型 $x^3$ 的 Hessian 及其判别式，找出能区分二者的量。

解答 #h-ce21abb18c62a7fc（对应 @h-8d8833d9c0d88737）：把 $(A,B,C,D)=(1,0,0,1)$ 代入已证的 Hessian 公式，得 $K_f=9xy$，故 $\Delta_2(K_f)=81$。原三次判别式为 $-27$，所以 $81=-3(-27)$。双根型 $x^2y$ 的 Hessian 是 $-x^2$，三重根型 $x^3$ 的 Hessian 为零。两个二次判别式都为零；在 $(1,0)$ 处两个 Hessian 分别取 $-1$ 和 $0$，所以实际二次型不同。

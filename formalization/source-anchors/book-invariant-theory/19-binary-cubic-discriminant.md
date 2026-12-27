# #h-019a75cc036ac938 二元三次型的括号判别式

教材来源为 Git 修订 `b43f8c35f2ac5bf5c8408f6e413bbdd5f982e09d` 的 `books/invariant-theory/17_binary_cubic_brackets_discriminant_and_null_fiber.md` 第 5–24 行。

命题 #h-8c440b0ae82495ef（三次型的括号公式）。对实际二元三次型 $f=A x^3+Bx^2y+Cxy^2+D y^3$，设 $\Delta_3(f)=B^2C^2-4AC^3-4B^3D-27A^2D^2+18ABCD$。若 $f=\ell_1\ell_2\ell_3$，其中 $\ell_i=\alpha_i x+\beta_i y$，则
$$
\Delta_3(f)=\prod_{i<j}(\alpha_i\beta_j-\alpha_j\beta_i)^2.
$$
在复数域上，实际替换 $f(z)\mapsto f(gz)$ 对 $g\in\mathrm{SL}_2$ 保持判别式。非零型的判别式为零当且仅当它有重射影根，即平方的非零线性型整除 $f$。

**证明。** 将三个线性型的乘积展开，提取 $x^3,x^2y,xy^2,y^3$ 的系数并代入判别式。直接整理多项式得到三个括号平方的乘积，所以也包含无穷远处的根与重合因子。对任意复二元三次型，将 $y$ 置一，在复数域分解所得一元多项式，再齐次化并补足缺少的 $y$ 因子，就得到三个线性型。右替换将每个因子的系数行右乘 $g$，从而使各个括号乘以 $\det g$。最后，在非零型的分解中每个线性因子都非零，某个括号为零恰表示两行成比例。将该比例吸收到另一个因子，便得到一个非零线性型的平方因子。

# 第十七章　代数乘法能否提供一张非退化的配对表

矩阵代数里，$\operatorname{tr}(ab)$ 能将每个非零方向同某个方向配出非零值。这个现象不要求一定有熟悉的矩阵迹：只要一个线性泛函能让乘法配对非退化，就能把正则模和对偶认作同一个左模。还剩一个问题：将 $a$ 从乘积左边移到右边，是不变地移过去，还是必须先施加某个自同构？

## 17.1 一个泛函就控制整个正则模的对偶

设 $A$ 为域 $\mathbb F$ 上非零的有限维有幺结合代数。称线性泛函 $\ell:A\to\mathbb F$ 为 **Frobenius 泛函**，若双线性型 $(a,b)\mapsto\ell(ab)$ 非退化。存在这种泛函的代数称为 Frobenius 代数；若能选到同时满足 $\ell(ab)=\ell(ba)$ 的泛函，才称为对称代数。有限维下，方阵型配对只需验证一侧无核，另一侧随即成立。

让 $A^*=\operatorname{Hom}_{\mathbb F}(A,\mathbb F)$ 按
$$
(x\cdot f)(b)=f(bx),\qquad (f\cdot x)(b)=f(xb)
$$
成为双模。乘法次序不能随便改，否则左、右作用会交换。

**定理 17.1（正则模判据）。** 在左 $A$-模意义下，$A$ 与 $A^*$ 同构当且仅当 $A$ 是 Frobenius 代数。给定 $\ell$ 时，同构可以取 $\Theta_\ell(a)(b)=\ell(ba)$。

**证明。** Frobenius 配对非退化使 $\Theta_\ell$ 单射，维数相同所以双射。而 $\Theta_\ell(xa)(b)=\ell(bxa)=(x\cdot\Theta_\ell(a))(b)$，故保持左作用。反过来，若 $F:A\to A^*$ 是左模同构，则取 $\ell=F(1)$。因为 $F(a)=a\cdot F(1)$，故 $F(a)(b)=\ell(ba)$；$F$ 的可逆性正好说明配对非退化。

## 17.2 移位过程中的 Nakayama 自同构

**定理 17.2（移位与变更泛函的公式）。** 若 $\ell$ 是 Frobenius 泛函，有唯一代数自同构 $\nu_\ell$，满足
$$
\ell(ab)=\ell\bigl(b\,\nu_\ell(a)\bigr)\qquad(a,b\in A).
$$
任意另一 Frobenius 泛函都唯一形如 $\ell'(a)=\ell(au)$，其中 $u\in A^\times$。此时
$$
\nu_{\ell'}(a)=u\nu_\ell(a)u^{-1}.
$$
特别地，对称代数等价于其中一个（因此每一个）Frobenius 泛函的 Nakayama 自同构是内自同构。

**证明。** 由前一同构，每个固定 $a$ 的泛函 $b\mapsto\ell(ab)$ 唯一写成 $b\mapsto\ell(b\nu_\ell(a))$，所以 $\nu_\ell$ 存在且线性。交换一次或连续交换两次给
$$
\ell\bigl(b\nu_\ell(aa')\bigr)
=\ell(aa'b)=\ell(a'b\,\nu_\ell(a))
=\ell\bigl(b\nu_\ell(a)\nu_\ell(a')\bigr).
$$
由非退化性得乘法性；同理 $\nu_\ell(1)=1$。若 $\nu_\ell(a)=0$，则 $\ell(ab)=0$ 对所有 $b$ 成立，故 $a=0$，有限维保证它可逆。

任一线性泛函都经 $\Theta_\ell$ 唯一写成 $\ell'(a)=\ell(au)$。其新配对为 $(a,b)\mapsto\ell(ab u)$；由旧配对非退化，新配对非退化当且仅当右乘 $u$ 可逆。若右乘可逆，存在 $v$ 使 $vu=1$，又由 $(uv-1)u=0$ 和单射性得 $uv=1$，故 $u$ 是单位。反过来也显然。最后
$$
\ell'(ab)=\ell(abu)=\ell\bigl(bu\nu_\ell(a)\bigr),\qquad
\ell'(b\nu_{\ell'}(a))=\ell\bigl(b\nu_{\ell'}(a)u\bigr),
$$
比较两式并用非退化性，即得变更公式。一个泛函对称恰当且仅当它的 $\nu$ 为恒等；沿所有可换泛函恰能消去内自同构，故得最后结论。

因此某个配对本身不对称，并不能单独判定代数不是对称代数；必须检查这个扭转能否由一个单位的共轭消去。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 在 $\mathbb F[x]/(x^r)$（$r\ge1$）中，用系数最高次项构造 Frobenius 泛函，并求 Nakayama 自同构。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 在 $M_2(\mathbb R)$ 上，先用迹证明对称性。再令 $D=\operatorname{diag}(1,2)$、$\ell'(a)=\operatorname{tr}(aD)$，求 $\nu_{\ell'}(E_{12})$。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 在定理 17.1 的同构下，计算 $A^*$ 的右作用如何变成 $A$ 上经 $\nu_\ell$ 扭转的右作用。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 证明一个泛函是 Frobenius 的充要条件，可写成它的核不含任何非零左理想。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 证明二阶上三角矩阵代数没有 Frobenius 泛函，直接写出一般乘法配对在矩阵单位基中的矩阵。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)

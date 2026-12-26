# 第一百一十二章　算子空间的矩阵范数如何变成算子系统的正性

即使两个线性空间在通常意义下完全等距，把它们作为算子空间逐块放入大矩阵以后，范数也可能出现越来越大的差异。普通有界映射的控制不足以保证这种矩阵层级的一致性。在完全正理论中，矩阵正性早已成为基本对象；本章将同样的考虑推到不一定含单位、不一定保持伴随的线性子空间。我们先建立具体算子空间的矩阵范数，然后通过行空间、列空间和转置映射展示普通范数与完全有界范数的差异。最后构造 Paulsen 算子系统，将矩阵收缩性转化为完全正性，从而使先前的延拓定理可以用于一般线性映射。

## 112.1　具体算子空间与矩阵放大

设 $K$ 是复 Hilbert 空间，$E\subset B(K)$ 是范数闭复线性子空间，不要求含幺、对乘法封闭或对星封闭。称它为具体算子空间，并规定

$$
\|[x_{ij}]\|_{M_n(E)}=\|[x_{ij}]:K^n\to K^n\|,\qquad [x_{ij}]\in M_n(E).
$$

矩形矩阵同样通过 $K^q\to K^p$ 的算子范数赋值。这个定义保留了 $E$ 所在的具体算子结构，而不仅是抽象 Banach 范数。

设 $E\subset B(K),F\subset B(H)$。线性映射 $u:E\to F$ 的第 $n$ 阶放大记为 $u^{(n)}([x_{ij}])=[u(x_{ij})]$。称其完全有界，若

$$
\|u\|_{\rm cb}=\sup_{n\ge1}\|u^{(n)}\|<\infty.
$$

称其完全收缩，若 $\|u\|_{\rm cb}\le1$；称其完全等距，若所有放大均为等距映射。

**命题 112.1（基本矩阵范数关系）。** 对 $X\in M_n(E),Y\in M_m(E)$，有 $\|X\oplus Y\|=\max(\|X\|,\|Y\|)$。对适当尺寸的标量矩阵 $A,B$，$\|AXB\|\le\|A\|\|X\|\|B\|$。此外，$\|u\|\le\|u\|_{\rm cb}$，完全有界映射的复合满足 $\|v\circ u\|_{\rm cb}\le\|v\|_{\rm cb}\|u\|_{\rm cb}$。

**证明。** 第一式是作用于正交直和 Hilbert 空间上的块对角算子范数。第二式将两侧标量矩阵视为 $A\otimes I_K,B\otimes I_K$；其范数分别等于标量矩阵自身范数（零 Hilbert 空间的退化情形不影响不等式）。后两式分别由第一级包含在上确界内，以及 $(v\circ u)^{(n)}=v^{(n)}u^{(n)}$ 得到。证毕。

完全正映射是非常特殊的完全有界映射：如第四十四章的 Stinespring 分解 $\Phi(a)=V^*\pi(a)V$，每个放大都是相同 $V$ 的对角放大夹乘，故 $\|\Phi\|_{\rm cb}\le\|V\|^2=\|\Phi(1)\|=\|\Phi\|$。结合反向不等式，得到完全正映射的普通范数和完全有界范数相等。

## 112.2　行、列空间的差别

在 $M_d(\mathbb C)$ 中令 $R_d=\operatorname{span}\{E_{1j}:1\le j\le d\}$，$C_d=\operatorname{span}\{E_{j1}:1\le j\le d\}$，分别称行空间和列空间。定义线性等距 $u:R_d\to C_d$，$u(E_{1j})=E_{j1}$。普通范数上两者均为欧氏范数。

**命题 112.2（行列的完全有界范数）。** $\|u\|_{\rm cb}=\sqrt d$，且逆映射 $u^{-1}:C_d\to R_d$ 也具有完全有界范数 $\sqrt d$。

**证明。** 把 $M_n(R_d)$ 中元素写作 $\sum_{j=1}^d X_j\otimes E_{1j}$（$X_j\in M_n(\mathbb C)$）。借坐标交换的酉变换，它就具有一行块算子的形式 $[X_1,\ldots,X_d]$，其范数平方为 $\|\sum_jX_jX_j^*\|$。列空间对应范数平方为 $\|\sum_jX_j^*X_j\|$。因此

$$
\left\|\sum_jX_j^*X_j\right\|\le\sum_j\|X_j\|^2
\le d\left\|\sum_jX_jX_j^*\right\|,
$$

因为每个 $X_jX_j^*$ 都不超过总和。故 $\|u\|_{\rm cb}\le\sqrt d$。取 $n=d$、$X_j=E_{j1}$，有 $\sum_jX_jX_j^*=I_d$、$\sum_jX_j^*X_j=dE_{11}$，达到上界。交换行列并取 $X_j=E_{1j}$ 即得逆映射结果。证毕。

这说明即便单个向量上的范数完全一样，阵列中排列方式不同也使范数比例随空间维数增大。

## 112.3　用块正性表达收缩

**引理 112.3（块正性检验）。** 对任意 Hilbert 空间上的算子 $X$，

$$
\begin{pmatrix}I&X\\X^*&I\end{pmatrix}\ge0
\quad\Longleftrightarrow\quad \|X\|\le1.
$$

若 $P,Q$ 是正可逆算子，则更一般地

$$
\begin{pmatrix}P&X\\X^*&Q\end{pmatrix}\ge0
\quad\Longleftrightarrow\quad
\|P^{-1/2}XQ^{-1/2}\|\le1.
$$

两块可以作用于不同的 Hilbert 空间。

**证明。** 第一式可由二次型的 Cauchy–Schwarz 得充分性：$2|\langle\xi,X\eta\rangle|\le2\|\xi\|\|\eta\|\le\|\xi\|^2+\|\eta\|^2$。必要性取向量 $(\xi,\eta)=(-X\eta,\eta)$，得到 $\|\eta\|^2-\|X\eta\|^2\ge0$ 对所有 $\eta$ 成立。第二式用可逆块对角 $\operatorname{diag}(P^{-1/2},Q^{-1/2})$ 左右夹乘化到第一式。证毕。

设 $E$ 是含幺 C* 代数 $A$ 中的范数闭线性子空间。定义 $M_2(A)$ 中的算子系统

$$
\mathcal S(E)=\left\{\begin{pmatrix}\lambda1_A&x\\y^*&\mu1_A\end{pmatrix}:
\lambda,\mu\in\mathbb C,\ x,y\in E\right\}.
$$

它包含单位、对星封闭并且范数闭（各块压缩连续，标量单位空间和 $E$ 闭）。一般不对乘法封闭。对 $u:E\to B(H)$，定义含幺线性映射

$$
\Psi_u\begin{pmatrix}\lambda1_A&x\\y^*&\mu1_A\end{pmatrix}
=\begin{pmatrix}\lambda I_H&u(x)\\u(y)^*&\mu I_H\end{pmatrix}.
$$

左下块的表示没有歧义，且将其写为 $y^*$ 时 $y$ 的共轭线性变化被最后的取星抵消，因此整体映射复线性。

**定理 112.4（Paulsen 算子系统技巧）。** $u$ 完全收缩，当且仅当 $\Psi_u$ 含幺完全正。

**证明。** 先设 $\Psi_u$ 完全正。对 $X\in M_n(E)$、$\|X\|\le1$，在 $M_n(\mathcal S(E))$ 中将各二阶块按行列重新排列，得到 $\begin{pmatrix}I&X\\X^*&I\end{pmatrix}\ge0$。逐块应用 $\Psi_u$ 后，再按同样方式排列，得到 $\begin{pmatrix}I&u^{(n)}(X)\\u^{(n)}(X)^*&I\end{pmatrix}\ge0$，故 $\|u^{(n)}(X)\|\le1$。因为 $n$ 任意，$u$ 完全收缩。

反向，设 $u$ 完全收缩。任取 $M_n(\mathcal S(E))$ 中正元，重排其块为

$$
Z=\begin{pmatrix}P\otimes1_A&X\\X^*&Q\otimes1_A\end{pmatrix}\ge0,
$$

其中 $P,Q$ 是 $n\times n$ 标量正矩阵（压缩到对角块可知；$A$ 非零），$X\in M_n(E)$。若 $P,Q$ 可逆，引理 112.3 给 $\|P^{-1/2}XQ^{-1/2}\|\le1$，这里两侧标量放大时单位省略。$u$ 是线性的，故

$$
u^{(n)}(P^{-1/2}XQ^{-1/2})=P^{-1/2}u^{(n)}(X)Q^{-1/2};
$$

完全收缩性使其范数不超过一。通过引理的逆向得 $\begin{pmatrix}P\otimes I_H&u^{(n)}(X)\\u^{(n)}(X)^*&Q\otimes I_H\end{pmatrix}\ge0$。如果 $P$ 或 $Q$ 奇异，用 $P+\varepsilon I,Q+\varepsilon I$ 替代（原正元加上 $\varepsilon I$），先得结论，再令 $\varepsilon\downarrow0$，利用正锥范数闭性。所有矩阵级均保正，而且定义显然含幺，证毕。

这把一个未必要保星或保乘法的 $u$ 嵌入一个对星封闭的正映射 $\Psi_u$；随后可以调用第 46 章的 Arveson 延拓。这里不是断言原 $u$ 完全正，因为 $E$ 自身可能连单位都没有。

## 习题

[查看本章题解](SOLUTIONS.md#第一百一十二章)

<div data-mb-exercise="ch112-ex01">

**练习 112.1（完全有界范数的有限层下界）。** 当 $d=3$ 时明确写出行到列的等距映射在 $n=3$ 的一个矩阵元组，使范数从一变成 $\sqrt3$。普通层为何没有这种差异？

</div>

<div data-mb-exercise="ch112-ex02">

**练习 112.2（奇异对角块的约束）。** 若 $P\ge0$、$Q\ge0$ 且 $\begin{pmatrix}P&X\\X^*&Q\end{pmatrix}\ge0$，证明 $X$ 在 $\ker Q$ 上为零，且 $X^*$ 在 $\ker P$ 上为零。不要假设 $P,Q$ 可逆。

</div>

<div data-mb-exercise="ch112-ex03">

**练习 112.3（标量值有界泛函自动完全有界）。** 设 $f:E\to\mathbb C$ 为连续线性泛函。证明 $\|f\|_{\rm cb}=\|f\|$，提示在 $f^{(n)}(X)$ 上用两个标量单位列做测试。

</div>

<div data-mb-exercise="ch112-ex04">

**练习 112.4（Paulsen 系统中的非代数现象）。** 令 $A=M_2(\mathbb C)$，$E=\operatorname{span}\{E_{12}\}$。证明 $\mathcal S(E)$ 一般不对乘法封闭，并验证 $u(E_{12})=z$（标量）给出的 $\Psi_u$ 含幺完全正恰当 $|z|\le1$。

</div>

<div data-mb-exercise="ch112-ex05">

**练习 112.5（放大级别中的区别）。** 令 $u:R_d\to C_d$ 为行列转换且 $d\ge2$。说明其 Paulsen 系统映射虽在标量块级保持正性，却不是完全正映射，明确给一个失败的矩阵级正元。

</div>

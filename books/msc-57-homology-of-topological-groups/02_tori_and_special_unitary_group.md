# 第二章　计算环面与 SU(2) 的同调乘法

在二维环面里，一圈可以沿第一坐标走，另一圈可以沿第二坐标走。把它们当作两族群元素相乘，独立的两个参数正好走遍环面，所得同调类位于二次。交换两圈，曲面仍被走遍，但两个参数的定向反过来。$SU(2)$ 的最低正次同调在三次，而它的六次同调为零，因此三次生成元的平方被次数限制。下面分别从乘积结构和次数限制算出这两种情形。

## 2.1 直积群怎样传下乘法和余乘

沿用第一章的域 $k$ 与记号 $H(G)=H_*(G;k)$。若 $G$ 和 $L$ 为拓扑群，则 $G\times L$ 逐坐标相乘。它的群乘法先交换中间两个因子，将 $(g,\ell,g',\ell')$ 排成 $(g,g',\ell,\ell')$，再分别作两次群乘法。同样，对角将两个群的对角交错排列。将这两个过程带到同调，便可把一个复杂的直积群分成两个较简单的计算。

**命题 2.1（直积群的 Hopf 运算）。** 对拓扑群 $G,L$，用 Künneth 同构将 $H(G\times L)$ 识别为 $H(G)\otimes H(L)$。其乘法在齐次张量上为

$$
(a\otimes b)\star(c\otimes d)
=(-1)^{|b||c|}(a\star c)\otimes(b\star d).
$$

取 $\Delta_G(a)=\sum_i a_i'\otimes a_i''$ 与 $\Delta_L(b)=\sum_j b_j'\otimes b_j''$ 的齐次张量展开，则

$$
\Delta_{G\times L}(a\otimes b)
=\sum_{i,j}(-1)^{|a_i''||b_j'|}
(a_i'\otimes b_j')\otimes(a_i''\otimes b_j'').
$$

单位为 $1_G\otimes1_L$，余单位为 $\varepsilon_G\otimes\varepsilon_L$，反极为 $S_G\otimes S_L$，其中 $k\otimes k$ 取通常识别为 $k$。

**证明。** 在群乘法的四因子式中，交换的两个中间类恰为 $b,c$。第一章引理 1.1 给出换位符号，外积自然性将两次群乘法对应为 $a\star c$ 与 $b\star d$。对角从 $(g,\ell)$ 起，先分别取对角得到 $(g,g,\ell,\ell)$，再交换中间因子，得到 $(g,\ell,g,\ell)$。因此在每个张量项上，换位的是 $a_i'',b_j'$，得到给定的余乘公式。单位、到一点的映射与反演均逐坐标进行，利用自然性即可得到剩余三个式子。

## 2.2 从一个圆到任意维环面

**外部输入（球面的同调）。** 对 $n\ge1$，球面 $S^n$ 的 $k$ 系数奇异同调在次数 $0,n$ 各为一维，在其他次数为零。这里使用 Chris Wendl 讲义第 26 节第 167 页的球面同调结论，取系数群为域 $k$ 的加法群。本章用它确定圆群与 $SU(2)$ 的生成元及次数，球面的同调计算留在所引讲义。[Topologie 讲义第 26 节](https://www2.mathematik.hu-berlin.de/~wendl/Sommer2025/Topologie3/lecturenotes.pdf#page=175)

把圆群写为 $S^1=\{z\in\mathbb C:|z|=1\}$，用复数乘法，取任一非零类 $a\in H_1(S^1;k)$。圆群路径连通，故零次单位 $1$ 生成 $H_0$。$a\star a=0$，因为 $H_2(S^1;k)=0$。余乘的总次数为 $1$，所以只有两端项。由余单位确定系数，得

$$
\Delta(a)=a\otimes1+1\otimes a,\qquad S(a)=-a,\qquad\varepsilon(a)=0.
$$

**定理 2.2（环面的同调 Hopf 代数）。** 设 $T^n=(S^1)^n$，$n\ge1$，用逐坐标乘法。取 $a_i$ 为第 $i$ 个圆因子的类 $a$ 经单位插入映射 $i_i:S^1\to T^n$ 的像。则

$$
H(T^n)\cong \Lambda_k(a_1,\ldots,a_n),\qquad |a_i|=1
$$

作为分次代数成立。其余乘由 $\Delta(a_i)=a_i\otimes1+1\otimes a_i$ 以及分次张量积中的乘法确定。余单位在正次为零，反极在每个长度为 $q$ 的外代数单项式上乘以 $(-1)^q$。

**证明。** 反复应用 Künneth，同调的外积基由每个因子在 $1,a$ 中选一个组成，恰对应于指标子集 $I\subseteq\{1,\ldots,n\}$。通过命题 2.1 的乘积公式，若 $I=\{i_1<\cdots<i_q\}$，这个基元素等于 $a_{i_1}\star\cdots\star a_{i_q}$。每次将新因子的 $a$ 乘入时，原来在它右边的因子均为单位，故不会新增换位符号。$a_i^2=0$，因为 $i_i$ 是连续群同态，且圆群中的 $a^2=0$。又因 $T^n$ 交换，$a_i\star a_j=-a_j\star a_i$。这些关系将每个单项式写成递增指标的单项式或零，而递增单项式已经是向量空间的一组基。因此得到外代数同构。

由 $i_i$ 的自然性，每个 $a_i$ 都为本原元，故 $S(a_i)=-a_i$。由于 $T^n$ 交换，反演是连续群同态，其诱导映射保持乘法，因而在长度 $q$ 的单项式上总共给出 $(-1)^q$。余乘与乘法相容，所以生成元上的值确定整个余乘。特征为二时换位负号等于正号，但 $a_i^2=0$ 的论证来自圆群二次同调为零，依然有效。

**例题 2.3（二维环面的交叉项）。** 在 $T^2$ 中记 $a=a_1$、$b=a_2$，令 $c=a\star b$。外积基说明 $c\ne0$。由分次张量积乘法，

$$
\begin{aligned}
\Delta(c)
&=(a\otimes1+1\otimes a)\cdot(b\otimes1+1\otimes b)\\
&=c\otimes1+a\otimes b-b\otimes a+1\otimes c.
\end{aligned}
$$

负号来自 $(1\otimes a)\cdot(b\otimes1)$ 中两个一次因子的交换。交换整个张量时，$a\otimes b$ 又变成 $-b\otimes a$。这样两项共同符合第一章的分次余交换律。不论域的特征如何，两个交叉项占据不同的基位置，故二次类 $c$ 不是本原元。

## 2.3 非交换的群如何给出只有两个次数的代数

令 $SU(2)$ 为行列式等于 $1$ 的二阶复酉矩阵群，取矩阵空间的子空间拓扑。矩阵乘法连续，取逆在酉矩阵上就是取共轭转置，因而也连续。

**命题 2.4（$SU(2)$ 与 $S^3$）。** 把 $S^3$ 视为 $\mathbb C^2$ 的单位球面，则

$$
\Phi:S^3\longrightarrow SU(2),\qquad
(\alpha,\beta)\longmapsto
\begin{pmatrix}
\alpha&-\overline\beta\\
\beta&\overline\alpha
\end{pmatrix}
$$

是同胚。

**证明。** 两列正交且各自范数为一，且行列式为 $|\alpha|^2+|\beta|^2=1$，故公式落在 $SU(2)$ 中。反之，给一个 $SU(2)$ 矩阵，第一列为某个单位向量 $(\alpha,\beta)$。它的复正交补为一维，由单位向量 $(-\overline\beta,\overline\alpha)$ 张成，故第二列是该向量乘以一个模为一的复数 $\lambda$。行列式等于 $\lambda$，所以 $\lambda=1$。因此取第一列就是 $\Phi$ 的逆。两方向都是矩阵坐标的连续函数，故为同胚。

**定理 2.5（$SU(2)$ 的同调 Hopf 代数）。** 取非零类 $z\in H_3(SU(2);k)$。则

$$
H(SU(2))=k1\oplus kz,\qquad |z|=3,\qquad
z\star z=0,\qquad
\Delta(z)=z\otimes1+1\otimes z,\qquad S(z)=-z .
$$

这里 $\Delta(1)=1\otimes1$、$\varepsilon(1)=1_k$、$\varepsilon(z)=0$，所以写出的运算决定了全部 Hopf 结构。

**证明。** 由命题 2.4 和球面的同调，$H_0,H_3$ 各为一维，其他次数为零。因乘积次数相加，$z\star z\in H_6=0$。余乘的总次数为 $3$，张量的非零部分只允许反映在 $(3,0)$ 和 $(0,3)$ 两种次数上，再用余单位方程，便得到所给的余乘。于是 $z$ 是本原元，反极为 $-z$。其余运算已经由第一章的单位和余单位确定。

比如对角矩阵 $\operatorname{diag}(i,-i)$ 与矩阵 $\bigl(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\bigr)$ 都在 $SU(2)$，但两个乘积互为负矩阵，所以 $SU(2)$ 并非交换群。它的 Pontryagin 代数仍满足分次交换律，因为只有单位和 $z$ 两个基元素，单位与各元素交换，而 $z^2$ 为零。这个例子中，决定同调乘积的是球面同调的次数结构。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（整数矩阵在环面同调上的效果）。** 令 $F:T^2\to T^2$，$F(z,w)=(z^2w,zw^{-1})$。取两个圆因子的生成元 $a,b$。证明 $F_*$ 在 $H_1$ 中满足 $F_*(a)=2a+b$、$F_*(b)=a-b$，并求 $F_*(a\star b)$。整数系数在各式中视为 $k$ 中的元素。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（三个一次生成元的余乘）。** 在 $T^3$ 中依因子次序取生成元 $a,b,c$，计算 $\Delta(a\star b\star c)$ 的八项及其符号。判断这个三次类是否本原，并求它的反极。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（把圆和 $SU(2)$ 相乘）。** 求 $H(S^1\times SU(2))$ 的分次基、乘法关系与各基元素的余乘。特别计算一次与三次生成元的积的反极。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（环面高次类能否本原）。** 证明对任意域 $k$，$H_*(T^n;k)$ 中的正次数齐次本原元都在 $H_1$ 中。说明为何在特征二时，证明仍可从分次张量积的基系数判断。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（交换子映射对正次数同调的作用）。** 令 $G=SU(2)$，定义 $C:G\times G\to G$ 为 $C(g,h)=ghg^{-1}h^{-1}$。用 $H(G)$ 的次数及 Künneth 基证明，$C_*$ 在每个正次数同调群上都为零。

</div>

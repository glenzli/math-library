# 第十四章　为什么第二次投影只需落到一个半空间

外梯度法的一轮要找两次最近点。如果可行集由许多相交的约束给出，这两次计算可能都不便宜。第一次最近点却不只给出一个可行点，还留下了一条有用的法向量：所有可行点都在它背后的同一个半空间里。第二次只投到这个半空间，通常会暂时离开可行集，但控制误差所需的两条内积不等式仍然成立。本章把这一点证明到底，直到无限维 Hilbert 空间中的弱收敛。

## 14.1 保存第一次投影的法向量

令 $H$ 为实 Hilbert 空间，$K\subset H$ 为非空闭凸集，$F:H\to H$ 在 $K$ 上单调，并暂设 $F$ 在 $H$ 上为 $L$-Lipschitz，其中 $L>0$。要求解的是第二章的 $\operatorname{VI}(K,F)$：
$$
u\in K,\qquad \langle F(u),v-u\rangle\ge0\quad(v\in K).
$$
与第三章的外梯度不同，主迭代点不必可行，所以需要定义 $F$ 在 $K$ 以外的值。对 $x\in H$、步长 $\tau>0$，计算
$$
y=P_K(x-\tau F(x)),\qquad a=x-\tau F(x)-y,\qquad
D=\{z\in H:\langle a,z-y\rangle\le0\},
\qquad x^+=P_D(x-\tau F(y)).
\tag{14.1}
$$
由投影的内积刻画，$K\subseteq D$。若 $a=0$，则 $D=H$；否则对任意 $w\in H$，
$$
P_D(w)=w-\frac{\max\{0,\langle a,w-y\rangle\}}{\|a\|^2}\,a.
\tag{14.2}
$$
验证这个式子只有两步：若 $w$ 已在 $D$ 内，不必动；否则右侧在边界上，且 $w-P_D(w)$ 是正倍数的 $a$，与任何指向半空间内的位移内积非正，这正是投影的刻画。

例如 $H=\mathbb R^2$、$K=[0,\infty)^2$、$F(x_1,x_2)=(x_2+2,5/2-x_1)$。其线性部分反对称，所以 $F$ 单调且可取 $L=1$。由 $x=(1,1)$、$\tau=1/2$ 得 $y=(0,1/4)$、$a=(-1/2,0)$，即 $D=\{z_1\ge0\}$。第二次投影的输入为 $(-1/8,-1/4)$，输出为 $(0,-1/4)$，果然不在 $K$。因此需要一条可行输出时，应取 $y$，而不是把 $x^+$ 当作满足原约束的点。

## 14.2 两条内积足以控制平方距离

**引理 14.1（半空间的一步估计）。** 对（14.1）产生的 $x,y,x^+$ 及任意 $v\in K$，下式成立，不要求 $F$ 单调或 Lipschitz：
$$
\begin{aligned}
2\tau\langle F(y),y-v\rangle
&\le\|x-v\|^2-\|x^+-v\|^2-\|x-y\|^2-\|x^+-y\|^2\\
&\quad+2\tau\langle F(x)-F(y),x^+-y\rangle .
\end{aligned}
\tag{14.3}
$$

**证明。** 因 $v\in D$，在第二次投影的刻画中用 $v$ 作比较点，得到 $\langle x-x^+-\tau F(y),x^+-v\rangle\ge0$。乘二并整理平方距离，再把内积的比较点从 $x^+$ 改到 $y$，得
$$
2\tau\langle F(y),y-v\rangle
\le\|x-v\|^2-\|x^+-v\|^2-\|x-x^+\|^2
+2\tau\langle F(y),y-x^+\rangle .
$$
展开 $-\|x-x^+\|^2$ 时，交叉项为 $2\langle x-y,x^+-y\rangle$。虽然 $x^+$ 未必在 $K$ 中，但它在 $D$ 中，于是 $\langle x-y,x^+-y\rangle\le\tau\langle F(x),x^+-y\rangle$。代入即得（14.3）。这恰好解释了第二次投影可换成半空间：第三章证明所用的约束，在大集合 $D$ 上依然有效。

设 $0<\tau<1/L$。交叉项至多为 $\tau L(\|x-y\|^2+\|x^+-y\|^2)$。取 $v$ 为一个解 $u$，单调性给 $\langle F(y),y-u\rangle\ge\langle F(u),y-u\rangle\ge0$，故
$$
\|x^+-u\|^2+(1-\tau L)(\|x-y\|^2+\|x^+-y\|^2)\le\|x-u\|^2 .
\tag{14.4}
$$
从初值 $x_0$ 迭代得到 $(x_k,y_k)$ 后，式（14.4）求和，两个位移的平方都可求和，从而都趋零；其中至少一轮有 $\|x_k-y_k\|\le\|x_0-u\|/\sqrt{N(1-\tau L)}$，这里 $0\le k<N$。若想给可行的间隙证书，仍可在（14.3）用任意 $v\in K$ 作比较点：对有界非空比较集 $E\subset K$ 积累并用单调性，得到
$$
g_E\!\left(\frac1N\sum_{k=0}^{N-1}y_k\right)
\le\frac{\sup_{v\in E}\|x_0-v\|^2}{2\tau N},
\qquad
g_E(z)=\sup_{v\in E}\langle F(v),z-v\rangle .
\tag{14.5}
$$
取平均的是可行点 $y_k$；把它换成 $x_k$ 可能连可行性都失去。

## 14.3 不需要抽出范数收敛子列

**定理 14.2（主迭代和可行点有同一弱极限）。** 在上述 Hilbert 空间假设下，设变分不等式有解，$0<\tau<1/L$。从任意 $x_0\in H$ 出发，$x_k$ 和 $y_k$ 均弱收敛到同一个解。在有限维中弱收敛就是范数收敛。

**证明。** 式（14.4）给出有界性以及 $\|x_k-y_k\|\to0$。有界序列有弱收敛子列：序列的闭线性张成空间可分，可取其中一组有限或可数正交规范基；逐坐标抽子列后对角化，有限坐标平方和有统一上界，故极限坐标平方可求和。有限坐标测试再用 Cauchy–Schwarz 控制尾部，得到对该闭子空间每个测试向量的内积收敛；整个 $H$ 中的测试向量先投到这个子空间即可。

若 $x_{k_j}\rightharpoonup p$，则 $y_{k_j}\rightharpoonup p$。闭凸集 $K$ 对弱极限封闭：若 $p\notin K$，取 $q=P_Kp$，则 $\langle p-q,y_{k_j}-q\rangle\le0$，取弱极限后变成 $\|p-q\|^2\le0$，矛盾。固定任意 $v\in K$，先用单调性，再用第一次投影，得到
$$
\langle F(v),v-y_k\rangle
\ge\langle F(y_k),v-y_k\rangle
\ge\left\langle \frac{x_k-y_k}{\tau}+F(y_k)-F(x_k),v-y_k\right\rangle.
$$
右端趋零，因为 $\|v-y_k\|$ 有界、$\|x_k-y_k\|\to0$、$\tau$ 固定且 $F$ Lipschitz。沿子列取极限，得到 $\langle F(v),v-p\rangle\ge0$。这个不等式里的 $F(v)$ 是固定向量，无须对 $F(y_k)$ 直接取弱极限。由第三章命题 3.5 的 Minty 等价式，$p$ 是解；该等价式只在 $K$ 内用连续性和单调性。

最后，若 $p,q$ 是两个弱子列极限，则都是解，与它们的平方距离各有极限。差值可以写成
$$
\|x_k-p\|^2-\|x_k-q\|^2
=2\langle x_k,q-p\rangle+\|p\|^2-\|q\|^2.
$$
沿趋向 $p$ 和 $q$ 的弱子列，这个差分别趋于 $-\|p-q\|^2$、$\|p-q\|^2$。全列差值已有极限，故两者必须相等，$p=q$。如果全列不弱收敛到 $p$，就有一个测试向量和一条子列，它们的内积离目标值至少一个固定正数；再抽弱收敛子列便给出另一个弱极限，矛盾。因此全列弱收敛，$y_k$ 随之有同一弱极限。

## 继续阅读

- Yair Censor、Aviv Gibali、Simeon Reich，[The Subgradient Extragradient Method for Solving Variational Inequalities in Hilbert Space](https://doi.org/10.1007/s10957-010-9757-3)，给出半空间外梯度及与非扩张映射不动点的联合问题。本章只处理单个变分不等式。

## 习题

[本章习题解答](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 令 $a=(2,-1)$、$y=(1,3)$。求 $w=(4,1)$ 与 $w'=(0,3)$ 到 $D=\{z:\langle a,z-y\rangle\le0\}$ 的投影，分别验证内积刻画。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 沿用第 14.1 节的正象限、算子及初值。求该变分不等式的全部解，用同一个试探点计算第三章的双投影输出，再比较半空间输出与双投影输出到解的距离。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 若 $F$ 在 $K$ 上还满足 $\mu$-强单调，而原始迭代 $x_k$ 不必在 $K$，从（14.3）导出原始迭代到解的平方距离至多按因子 $1-ab/(a+b)$ 缩小，其中 $a=1-\tau L$、$b=2\tau\mu$。不要把 $x_k$ 偷换为可行点来使用强单调性。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 取 $K=H=\mathbb R$、$F(x)=x$，按端点步长 $\tau=1/L$ 迭代。求 $y_k,x_{k+1}$，说明为什么（14.5）的间隙保证可以继续成立，而定理 14.2 不可直接放宽到这个步长。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 令 $K=H=\ell^2$，$(F(x))_j=x_j/j$（$j\ge1$）。验证 $\tau\in(0,1)$ 时每个初值都在范数下收敛到零，却不存在对所有初值统一成立的严格单步压缩因子。

</div>

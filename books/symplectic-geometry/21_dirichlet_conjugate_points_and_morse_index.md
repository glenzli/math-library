# 第二十一章　Dirichlet 共轭点与 Morse 指数

一个变分问题的负方向是全区间的对象；共轭点却只说「到某个时刻，存在一个先后两次为零的解」。为什么可以用后者数出前者？不能只因为两边碰巧在常系数例子里相等。本章把变长度的 Dirichlet 二次型拉回一个固定函数空间。每到一个共轭时刻，导数在零空间上恰是一份负的边界动量平方，故每个零方向都只从正走向负。同一份边界平方也出现在上一章的 Maslov 穿越型里。

## 21.1　把变长区间移回固定空间

取 $T>0$，$Q:[0,T]\to\operatorname{Sym}_n(\mathbb R)$ 为 $C^1$ 的实对称矩阵函数。对 $0<\tau\le T$，在 $H^1_0(0,\tau;\mathbb R^n)$ 上考虑
$$
I_\tau(u)=\int_0^\tau \left(|u'(t)|^2+\langle Q(t)u(t),u(t)\rangle\right)dt .
\tag{21.1}
$$
$H^1_0$ 要求两个端点的值都为零。Morse 指数 $\operatorname{ind}I_\tau$ 是使二次型负定的线性子空间的最大维数；零度指相应双线性型的核维数。零度不能计入负指数。

取 $v(x)=u(\tau x)$，把二次型转到 $H=H^1_0(0,1;\mathbb R^n)$，以 $\langle v,w\rangle_H=\int_0^1\langle v',w'\rangle dx$ 为内积：
$$
I_\tau(v)=\frac1{\tau}\int_0^1|v'|^2dx+
\tau\int_0^1\langle Q(\tau x)v,v\rangle dx.
\tag{21.2}
$$
现在用同一个符号表示已经拉回的二次型。第二项在 $H$ 上由紧自伴算子 $K_\tau$ 代表：$H\hookrightarrow L^2(0,1)$ 紧，而乘对称矩阵后再作用嵌入的伴随给所需算子。这里的紧性可直接用 $|v(x)-v(y)|\le |x-y|^{1/2}\|v'\|_{L^2}$、零端值及 Arzelà–Ascoli。相应算子是
$$
A_\tau=\tau^{-1}I+K_\tau .
$$
$Q$ 的 $C^1$ 性质使该族按算子范数 $C^1$；紧自伴算子的谱定理保证负空间及零空间有限维，且零若在谱中则孤立。由 $v(0)=0$ 的积分公式，$\|v\|_{L^2}\le\|v'\|_{L^2}$，故足够短时 (21.2) 正定。

## 21.2　零空间与穿越导数

记某个 $\tau>0$ **与起点共轭**，若常微分方程
$$
-u''+Q(t)u=0,\qquad u(0)=u(\tau)=0
\tag{21.3}
$$
有非零解，重数为这份解空间的维数。它正是 $\ker A_\tau$ 的维数：二次型偏振后取弱方程即得 (21.3)，反之分部积分即回到核。弱方程中的 $u$ 在一维连续，$Q u$ 连续，故对 $u''=Qu$ 两次积分给一个经典 $C^2$ 解，不需在端点额外假定导数条件。

**引理 21.1（穿越导数为负）。** 若 $\tau_0$ 是共轭时刻，固定 $v(x)=u(\tau_0 x)$，其中 $u$ 满足 (21.3)。则
$$
\left.\frac{d}{d\tau}I_\tau(v)\right|_{\tau=\tau_0}
=-|u'(\tau_0)|^2 .
\tag{21.4}
$$
因而 $\langle A'_{\tau_0}v,v\rangle_H$ 在 $\ker A_{\tau_0}$ 上负定。

**证明。** 对 (21.2) 求导时保持 $v$ 不变，换回 $t=\tau_0 x$，得到
$$
\frac1{\tau_0}\int_0^{\tau_0}
\left(-|u'|^2+\langle Qu,u\rangle+t\langle Q'u,u\rangle\right)dt.
$$
被积式是 $t(\langle Qu,u\rangle-|u'|^2)$ 的导数：其余项为 $2t\langle u',Qu-u''\rangle=0$。在 $t=0$，外面的 $t$ 消去边界；在 $t=\tau_0$，$u=0$，于是得 (21.4)。若非零解再有 $u'(\tau_0)=0$，二阶方程的初值唯一性从该端点向回推会给零解，矛盾。所以负定，而不只是半负定。

## 21.3　负指数每次只向一个方向改变

设 $A_{\tau_0}$ 有核 $E$，把 $H$ 正交分解为 $E\oplus E^\perp$。在 $E^\perp$ 上它有有界逆，因为零是孤立的。对附近 $A_\tau$ 以这份不动的分解写成
$$
A_\tau=
\begin{pmatrix}B_\tau&D_\tau\\D_\tau^*&C_\tau\end{pmatrix}.
$$
$C_\tau$ 仍可逆。完成平方（将第二个变量加上 $C_\tau^{-1}D_\tau^*$ 作用于第一个变量）把对应的二次型按可逆变量代换化为两块 $C_\tau$ 与 $B_\tau-D_\tau C_\tau^{-1}D_\tau^*$。在 $\tau_0$，$B_{\tau_0}=D_{\tau_0}=0$，所以后一块的导数正是 $A'_{\tau_0}$ 在 $E$ 上的限制。由 (21.4)，这份有限维块在时刻之前正定、之后负定，且附近没有别的零点。$C_\tau$ 的负指数不变：将 $C_{\tau_0}$ 按谱分成正、负空间，它在这两份上的相应符号均有远离零的统一界；小扰动则仍保持这两份上的符号。负指数至少等于旧负空间维数，又至多等于它，因为更大的负空间必与旧正空间相交。由此负指数跳增 $\dim E$。在没有核的区间，同一个正负空间比较直接给局部恒定。

所以共轭时刻均孤立；在足够小的正定区间外，它们构成紧区间中一个闭集，因此个数有限。得出 **Dirichlet Morse 指数公式**
$$
\operatorname{ind} I_T=\sum_{0<\tau<T}\dim\ker A_\tau .
\tag{21.5}
$$
若 $T$ 本身共轭，末端的零空间在 $T$ 时并不负定，所以索引仍只数严格小于 $T$ 的点，末端重数另作零度。这由前面的同一块分解取 $\tau\uparrow T$ 得到，而不是给末端计半个负方向。

## 21.4　和 Maslov 的符号对齐

将 $u,u'$ 写成辛坐标 $(q,p)$。方程化为 $\dot q=p,\ \dot p=Q(t)q$，沿两条解的辛配对导数为零，因为 $Q$ 对称。其流因而是辛线性同构。令 $V=\{(0,p):p\in\mathbb R^n\}$，$L(t)$ 是 $V$ 经这个流在 $t$ 的像；它是 Lagrange 子空间，且 $L(t)\cap V$ 正对应 (21.3) 中的解。若穿越时 $v=(0,p)$，沿同一个解延拓得到 $\dot v=(p,0)$，故[上一章](20_lagrangian_grassmannian_and_maslov_crossing.md)的穿越型为
$$
\Gamma_t(v,v)=\omega((0,p),(p,0))=-|p|^2 .
$$
它负定；以 $(0,p)$ 识别 (21.4) 的端点数据时，两个导数的符号与重数确实逐点相同。取小的 $t_*>0$ 使区间还正定，且假设 $T$ 不共轭，使两端都横截，则
$$
\operatorname{ind}I_T=-\mu_V\bigl(L|_{[t_*,T]}\bigr).
\tag{21.6}
$$
负号来自本书用的 $\omega((q,p),(q',p'))=q\cdot p'-p\cdot q'$，不是任意改写；如果仅看正的共轭重数，就会漏掉这个约定。我们只用有限区间的 Dirichlet 问题，不把结论直接搬到无限区间或不同边界条件。更广的谱流观点参见 [Robbin–Salamon，《The Spectral Flow and the Maslov Index》](https://academic.oup.com/blms/article-abstract/27/1/1/300026)。

## 习题

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 在标量情形取 $Q=-\kappa^2$、$\kappa>0$。求所有正共轭时刻与重数，并给出 $T$ 不共轭时的 Dirichlet 指数。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 对 $Q=\operatorname{diag}(-1,-4)$ 与 $T=5\pi/4$，列出所有共轭时刻和各自重数，求 Dirichlet 指数与相对 Maslov 指数。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 若对每个 $t$ 都有 $Q(t)\succeq0$，直接用积分证明没有正共轭时刻，并求任一区间的负指数。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 已知 $Q(t)\succeq-M I$，其中 $M>0$。用 Dirichlet 的一维 Wirtinger 不等式证明所有 $\tau<\pi/\sqrt M$ 都不共轭，并给出等号处可能共轭的例子。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 设 $Q=-I_2$，求 $T=\pi$ 时的指数和零度，再求 $T$ 略大于 $\pi$ 时的指数，并说明为什么不能把 $T=\pi$ 的两个零方向计入负指数。

</div>

[查看本章完整题解](SOLUTIONS.md#第二十一章)

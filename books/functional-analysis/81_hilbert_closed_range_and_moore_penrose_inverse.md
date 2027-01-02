# 第八十一章　Hilbert 空间算子的闭值域与 Moore–Penrose 广义逆

无穷维 Hilbert 空间中的最小二乘问题未必存在最优解。判断其可解性及稳定性，需要研究原算子的值域闭性，以及限制在核的正交补上的算子范数下界。本章建立闭值域定理及伴随算子的相应下界，并构造 Moore–Penrose 广义逆。

## 81.1 核的正交补与约化最小模

设 $T:H\to K$ 为同一标量域上的 Hilbert 空间之间的有界线性算子，记 $N=\ker T$、$M=N^\perp$、$R=\operatorname{ran}T$。因 $N$ 闭，有正交直和 $H=N\oplus M$。由伴随定义得 $(\operatorname{ran}T)^\perp=\ker T^*$，对 $T^*$ 应用同一结论并取正交补，由 $T^{**}=T$ 得

$$
R^\perp=\ker T^*,\qquad \overline{\operatorname{ran}T^*}=M.
$$

若 $T\ne0$，定义约化最小模（亦称缩减下界）

$$
\gamma(T)=\inf_{\substack{x\in M\\\|x\|=1}}\|Tx\|.
$$

当 $\gamma(T)>0$，有 $\|Tx\|\ge\gamma(T)\|x\|$ 对所有 $x\in M$ 成立。若 $Tx_j\to r$ 于 $K$，取 $z_j=P_Mx_j$，则 $Tz_j=Tx_j$ 且 $\|z_j-z_k\|\le\gamma(T)^{-1}\|Tx_j-Tx_k\|$。故 $(z_j)$ 在闭子空间 $M$ 中 Cauchy，存在极限 $z\in M$；由连续性得 $Tz=r$，即值域闭。反向，若 $R$ 闭，由 $H=N\oplus M$ 知 $B=T|_M:M\to R$ 是两个 Banach 空间间的有界线性双射，故由有界逆定理有 $\|B^{-1}\|<\infty$。由于 $T\ne0$，$M,R$ 均非零，由逆的算子范数定义有 $\|B^{-1}\|=\sup_{x\in M\setminus\{0\}}\|x\|/\|Tx\|=1/\gamma(T)$，从而 $\gamma(T)>0$。因此闭值域与严格正的约化最小模等价（此表述限于非零算子）。

## 81.2 伴随算子的闭值域定理

若 $R$ 闭，则 $K=R\oplus R^\perp$ 且 $T^*$ 在 $R^\perp$ 上为零。对 $r\in R$，有 $T^*r\in M$（因其与 $N$ 正交），而对 $x\in M$ 有 $\langle Bx,r\rangle_K=\langle x,T^*r\rangle_H$，故 $T^*|_R=B^*:R\to M$。若 $T\ne0$，由 $B$ 为有界同构及 $(B^*)^{-1}=(B^{-1})^*$，知 $\operatorname{ran}T^*=M$，且 $\ker T^*=R^\perp$。由伴随范数恒等式及81.1的结论得到

$$
\gamma(T^*)=\frac1{\|(B^*)^{-1}\|}
            =\frac1{\|B^{-1}\|}=\gamma(T).
$$

若先知道 $\operatorname{ran}T^*$ 闭，可对 $T^*$ 运用同样的方向，得到 $T^{**}=T$ 的值域闭。若 $T\ne0$ 且值域不闭，则 $T^*$ 值域也不闭，由 81.1 的判据两者缩减下界都是零，所以等式 $\gamma(T)=\gamma(T^*)$ 仍成立。零算子时两边都是零子空间，闭性显然；不必将单位球为空的缩减下界硬套进去。闭性与稳定下界是同一个现象的两种说法，也让我们能够从测试空间里更容易获得的伴随估计回到原方程。

## 81.3 最小二乘解与 Moore–Penrose 广义逆

当 $R$ 闭时，令

$$
T^\dagger=B^{-1}P_R:K\to H
$$

（零算子时取 $T^\dagger=0$。）因 $R$ 闭，对任意 $y\in K$，有 $\|Tx-y\|^2=\|Tx-P_Ry\|^2+\|y-P_Ry\|^2$。又 $P_Ry\in R$，故最小二乘解恰为满足 $Tx=P_Ry$ 的向量，组成仿射纤维 $T^\dagger y+N$。由于 $T^\dagger y\in M=N^\perp$，勾股等式给出它为其中唯一范数最小的解。由定义及 $P_R|_R=I_R$，当 $T\ne0$ 时有 $\|B^{-1}P_R\|\le\|B^{-1}\|$ 且在 $R$ 上限制即为 $B^{-1}$，故两者范数相等。综上

$$
TT^\dagger=P_R,\qquad T^\dagger T=P_M,\qquad
\|T^\dagger\|=1/\gamma(T)\quad(T\ne0).
$$

两个正交投影正是 Moore–Penrose 条件里的自伴部分；另外由 $P_RT=T$ 与 $P_MT^\dagger=T^\dagger$ 可得 $TT^\dagger T=T$ 和 $T^\dagger TT^\dagger=T^\dagger$，即四条条件全部成立。它们还唯一决定有界广义逆：若 $G:K\to H$ 也满足四式，$TG$ 是到 $R$ 的正交投影（由 $TGT=T$ 及 $(TG)^*=TG$），$GT$ 是核恰为 $N$ 的正交投影（同样由这两组条件）。故 $TG=P_R$、$GT=P_M$，而 $GTG=G$ 说明 $G$ 的像在 $M$ 中，于是 $G=B^{-1}P_R$；零算子时 $GTG=G$ 直接给出 $G=0$。一般的有界算子即使值域不闭，最小二乘的下确界仍是 $\|y-P_{\overline R}y\|$，但只有 $P_{\overline R}y\in R$ 才能达到。例如在 $\ell^2$ 上置 $Te_n=e_n/n$，值域稠密但不闭，$y=(1/n)_{n\ge1}$ 可以用截断的像逼近；若 $Tx=y$ 则所有 $x_n=1$，不属于 $\ell^2$，因此最优残差零无法达到。在仍能求最小范数解的定义域 $R+R^\perp$ 上（其闭包含 $\overline R\oplus R^\perp=K$，因而稠密），广义逆把 $r+w$（$r\in R,w\in R^\perp$）送到 $(T|_M)^{-1}r$，不再是有界算子：可用 $\|x_j\|=1$、$x_j\in M$、$\|Tx_j\|\to0$ 直接见到。

## 81.4 习题

<div data-mb-exercise="ch81-ex01">

**1. 约化最小模、广义逆与最小残差。** 令 $T:\mathbb R^3\to\mathbb R^4$ 由 $T(x_1,x_2,x_3)=(2x_1,x_2,0,0)$ 给出。求 $\gamma(T),T^\dagger,TT^\dagger,T^\dagger T$，并对任意 $y$ 写出最小残差范数。

</div>

<div data-mb-exercise="ch81-ex02">

**2. 求和算子的最小范数解。** 令 $T(x_1,x_2)=(x_1+x_2,0)$。求 $\gamma(T)$ 和 $T^\dagger(y_1,y_2)$，并通过正交投影或直接最小化验证结果。

</div>

<div data-mb-exercise="ch81-ex03">

**3. 单边右移的闭值域与广义逆。** 若 $T(x_1,x_2,\ldots)=(0,x_1,x_2,\ldots)$ 作用于 $\ell^2$，求 $T^*$、两个缩减下界及 $T^\dagger$。说明该算子具有闭值域但并非满射。

</div>

<div data-mb-exercise="ch81-ex04">

**4. 稠密非闭值域的最小二乘可解性。** 设 $\alpha>0$、$Te_n=n^{-\alpha}e_n$，目标向量为 $y_n=n^{-p}$，$p>1/2$。给出最小二乘解存在的充要条件，并计算无解时残差范数的下确界。

</div>

<div data-mb-exercise="ch81-ex05">

**5. 闭值域对小扰动的稳定性。** 若 $T$ 单射且 $\gamma(T)>0$，证明 $\|E\|<\gamma(T)$ 时 $T+E$ 仍单射且有闭值域。再构造具有非零核的闭值域算子，使存在任意小的扰动令其值域不闭。

</div>

[本章习题解答](SOLUTIONS.md#第八十一章)

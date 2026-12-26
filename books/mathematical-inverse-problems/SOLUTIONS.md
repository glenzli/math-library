# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由题给的级数判别，
$$
\sum_{n=1}^{\infty}|y_n^{(p)}|^2=\sum_{n=1}^{\infty}n^{-2p}
$$
收敛当且仅当 $2p>1$，所以 $y^{(p)}\in\ell^2$ 当且仅当 $p>1/2$。

由命题 1.2，若有解，则 $x_n=y_n^{(p)}/a_n=n^{1-p}$。它的平方和是 $\sum_{n\ge1}n^{-(2p-2)}$，收敛当且仅当 $2p-2>1$，即 $p>3/2$。这个条件也保证读数属于 $\ell^2$，因此它恰好是 $y^{(p)}\in\mathcal R(A)$ 的条件。此时唯一的解为 $x=(n^{1-p})_{n\ge1}$。特别地，$p=1/2$ 时读数不在 $\ell^2$ 中；$p=3/2$ 时读数在 $\ell^2$ 中，但商的平方和是发散的调和级数。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 沿用命题 1.4 的 $c_0=0$ 和 $c_m=1/a_m$（$m\ge1$）。由该命题，所求上确界不超过
$$
\left(c_m^2\delta^2+\sum_{n>m}|x_n|^2\right)^{1/2}.
$$
若 $m\ge1$，取 $\eta=\delta e_m$，则在保留的坐标中，噪声只落在放大因子为 $c_m$ 的第 $m$ 项上。命题 1.4 的误差恒等式给出等号。若 $m=0$，重建始终为零，误差等于 $\|x\|_2$，也就是上式的值，取 $\eta=0$ 即可。因此上式就是所求上确界，而且可以达到。

再限制 $\|x\|_2\le1$。尾和 $\sum_{n>m}|x_n|^2$ 至多为 $1$，取 $x=e_{m+1}$ 则恰好等于 $1$。所以对信号和噪声一同取上确界，结果是 $\sqrt{1+c_m^2\delta^2}$。无论怎样选 $m=m(\delta)$，这个量都不小于 $1$，不会趋于零。定理 1.5 固定了 $x$，而这里达到最大尾和的信号可以随截断点改变，两者并不矛盾。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 若 $m(\delta)$ 不趋于无穷，就有一个固定的 $L\in\mathbb N_0$，使得对任意小的正 $\delta$ 都可能有 $m(\delta)\le L$。于是可以选取一列趋于零的正数 $\delta_j$，使每个 $m(\delta_j)\le L$。

取固定信号 $x=e_{L+1}$，并对每个 $\delta_j$ 都使用精确读数 $v=Ax$。它满足 $\|v-Ax\|_2=0\le\delta_j$。由命题 1.4 的 $R_mA=P_m$，
$$
R_{m(\delta_j)}v=P_{m(\delta_j)}e_{L+1}=0.
$$
于是定理 1.5 中的上确界沿这列 $\delta_j$ 至少为 $1$，与假定矛盾。因此 $m(\delta)\to\infty$。

现在对充分小的正 $\delta$ 有 $m(\delta)\ge1$。取固定信号 $x=0$，但让读数随 $\delta$ 变化：$v=\delta e_{m(\delta)}$。这个读数满足 $\|v-Ax\|_2=\delta$。由定义 1.3，
$$
\|R_{m(\delta)}v-x\|_2=\frac{\delta}{a_{m(\delta)}}.
$$
它不超过假定趋于零的上确界，故 $\delta/a_{m(\delta)}\to0$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 由于 $s>0$，对 $n>m$ 有 $n^{2s}\ge(m+1)^{2s}$。故
$$
\|(I-P_m)x\|_2^2
=\sum_{n>m}|x_n|^2
\le (m+1)^{-2s}\sum_{n>m}n^{2s}|x_n|^2
\le \frac{M^2}{(m+1)^{2s}}.
$$
开平方就得到尾部估计。由于 $a_m=1/m$（$m\ge1$），命题 1.4 给出
$$
\|R_m(Ax+\eta)-x\|_2^2
\le (m\delta)^2+\left(\frac{M}{(m+1)^s}\right)^2.
$$

为了让这两个误差项处于同一数量级，先在正实数中解 $\delta t=Mt^{-s}$，得到 $t=(M/\delta)^{1/(s+1)}$。由 $\delta\le M$ 知 $t\ge1$，可取 $m=\lfloor t\rfloor\ge1$。此时 $m\le t<m+1$，所以
$$
m\delta\le t\delta,\qquad
\frac{M}{(m+1)^s}\le Mt^{-s},\qquad
t\delta=Mt^{-s}=M^{1/(s+1)}\delta^{s/(s+1)}.
$$
将两个上界分别平方、相加再开方，即得所求估计。选法和上界都没有用到 $x$ 或 $\eta$ 的具体坐标，所以同一个截断点适用于题中全部允许的信号和噪声。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 令 $t=(M/\delta)^{1/(s+1)}$，取 $n=\lceil t\rceil$。考虑两个信号
$$
x_+=Mn^{-s}e_n,\qquad x_-=-Mn^{-s}e_n.
$$
两者的加权平方和都恰好等于 $M^2$。分别取 $\eta_+=-Ax_+$ 和 $\eta_-=-Ax_-$。由 $a_n=1/n$ 和 $n\ge t$，
$$
\|\eta_\pm\|_2=Mn^{-(s+1)}\le Mt^{-(s+1)}=\delta.
$$
所以两组信号与噪声都符合题设，并且给出同一个读数 $Ax_\pm+\eta_\pm=0$。

规则 $T_\delta$ 对这个读数只能给出同一个结果。三角不等式给出
$$
2Mn^{-s}=\|x_+-x_-\|_2
\le \|T_\delta(0)-x_+\|_2+\|T_\delta(0)-x_-\|_2.
$$
因此至少有一个信号的重建误差不小于 $Mn^{-s}$。又因 $t\ge1$，有 $n\le t+1\le2t$，故
$$
Mn^{-s}\ge M(2t)^{-s}
=2^{-s}M^{1/(s+1)}\delta^{s/(s+1)}.
$$
这与练习 1.4 上界中的 $\delta$ 次幂相同。限制来自读数本身：它不能区分这两个信号，而不是某一种截断算法没有利用好读数。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解**

对角元非负有界，且 $\alpha=1>0$，所以由命题 2.2，唯一最小解为
$$
R_1g=\left(\frac{2\cdot4}{4+1},
\frac{(1/2)\cdot1}{1/4+1},0,\ldots\right)
=\left(\frac85,\frac25,0,\ldots\right).
$$
其残差为 $(-4/5,-4/5,-3,0,\ldots)$，故最小值为
$$
\left(\frac{32}{25}+9\right)+\frac{64+4}{25}=13.
$$
若把 $g_3$ 改成 $t$，公式 (2.1) 的第三项仍为零，其他项也不变，所以最小解不变。在泛函中，第三项的残差平方对所有候选都是同一个常数，只是由 $9$ 改成了 $t^2$。因此新的最小值为 $4+t^2$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解**

记 $k_j=\sigma_j/(\sigma_j^2+\alpha)$，$K=\sup_j k_j$。由命题 2.4 证明中的逐项估计，$K$ 有限。用命题 2.2 的公式 (2.1)，得到
$$
\|R_\alpha g-R_\alpha h\|^2
=\sum_j k_j^2|g_j-h_j|^2\le K^2\|g-h\|^2,
$$
故 $L_\alpha\le K$。反过来，取 $g=e_j$、$h=0$，商就等于 $k_j$。这对每个 $j$ 都成立，故 $L_\alpha\ge\sup_j k_j=K$。

对于 $\sigma_j=j/(j+1)$ 和 $\alpha=1$，每个 $\sigma_j<1$，由 $(1-\sigma_j)^2>0$ 得到 $k_j<1/2$。又因 $\sigma_j\to1$，有 $k_j\to1/2$，故 $L_1=1/2$。但对任意 $u=g-h\ne0$，
$$
\frac14\|u\|^2-\|R_1g-R_1h\|^2
=\sum_j\left(\frac14-k_j^2\right)|u_j|^2>0.
$$
每一项都非负，且在任一 $u_j\ne0$ 的坐标上严格为正，所以没有一对不同输入使商达到 $L_1$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解**

对 $a=\alpha,\beta$，记 $F_a=\|Ax_a-g\|^2$、$N_a=\|x_a\|^2$。命题 2.2 保证这两个参数下各有最小解。在参数 $\alpha$ 下用 $x_\beta$ 作比较，在参数 $\beta$ 下用 $x_\alpha$ 作比较，分别得到
$$
F_\alpha+\alpha N_\alpha\le F_\beta+\alpha N_\beta,\qquad
F_\beta+\beta N_\beta\le F_\alpha+\beta N_\alpha.
$$
移项可得
$$
\alpha(N_\alpha-N_\beta)\le F_\beta-F_\alpha
\le\beta(N_\alpha-N_\beta).
$$
因为 $\beta>\alpha$，两端的次序要求 $N_\alpha-N_\beta\ge0$。再由左边的不等式和 $\alpha>0$，得到 $F_\beta-F_\alpha\ge0$。开方即得所求。

若每个 $\sigma_j g_j$ 都为零，由 (2.1)，两个重建都是零，两个不等式都取等号。否则，至少一个坐标的分子 $\sigma_j g_j$ 非零；参数从 $\alpha$ 增为 $\beta$ 时，该坐标的绝对值严格下降，其他坐标的绝对值都不增加。把平方相加，得到 $N_\alpha-N_\beta>0$。此时 $F_\beta-F_\alpha\ge\alpha(N_\alpha-N_\beta)>0$，所以两个不等式都严格。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解**

由命题 2.5 的公式 (2.3) 和 $x^\dagger_j=\sigma_j w_j$，有
$$
(b_\alpha)_j=-\frac{\alpha\sigma_j}{\sigma_j^2+\alpha}w_j.
$$
同命题 2.2 的坐标公式一比较，就得到 $b_\alpha=-\alpha R_\alpha w$。用命题 2.4 分别估计 $R_\alpha\eta$ 和 $R_\alpha w$（均与零输入作比较），再用三角不等式，得
$$
\|R_\alpha g-x^\dagger\|
\le \|R_\alpha\eta\|+\alpha\|R_\alpha w\|
\le\frac{\delta}{2\sqrt{\alpha}}+\frac{C\sqrt{\alpha}}2.
$$
令 $s=\sqrt{\alpha}>0$。由 $(\sqrt{\delta/s}-\sqrt{Cs})^2\ge0$，
$$
\frac12\left(\frac{\delta}{s}+Cs\right)\ge\sqrt{C\delta}.
$$
等号恰在 $\delta/s=Cs$ 时成立，故使上界最小的参数为 $\alpha=\delta/C$，所得误差上界为 $\sqrt{C\delta}$。这里最小化的是估计式的右边，不是某一份记录的实际误差。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解**

取 $\eta^{(n)}=\delta_ne_n$，它的范数恰为 $\delta_n$。因为 $\sigma_n=\delta_n$，由命题 2.2，重建只有第 $n$ 项非零，且
$$
R_{\alpha_n}\eta^{(n)}
=\frac{\sigma_n\delta_n}{\sigma_n^2+\alpha_n}e_n
=\frac12 e_n.
$$
这些重建的范数都是 $1/2$，因而不趋于零。虽然 $\alpha_n\to0$，但 $\delta_n/\sqrt{\alpha_n}=1$，没有满足命题 2.7 中噪声项上界趋于零的条件。

若改用 $\alpha_n=\delta_n$，准确数据仍是零，且 $R_{\alpha_n}0=0$。由命题 2.4，对任意 $\|\eta^{(n)}\|\le\delta_n$，都有
$$
\|R_{\alpha_n}\eta^{(n)}-x^\dagger\|
\le\frac{\delta_n}{2\sqrt{\delta_n}}=\frac12\sqrt{\delta_n}.
$$
这个上界与扰动落在哪些坐标无关，并且随 $n\to\infty$ 趋于零。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 两个正奇异值依次为 $4,1/2$，右奇异向量依次为解空间的第一、第二个标准基向量，左奇异向量依次为数据空间的第三、第一个标准基向量。值域是第二坐标为零的平面。因此最近的可解数据是 $Q_rb^\delta=(-1/2,0,9)$，由命题 3.2，全空间最小残差范数是 $3$。

由定义 3.1，$T_1b^\delta=(9/4,0,0)$，故依式 (3.1)，
$$
b^\delta-AT_1b^\delta=(-1/2,0,0)+(0,3,0).
$$
第一项在被截掉的左奇异方向上，可以通过保留第二项拟合；第二项在左零空间中，任何解都无法拟合。

准确数据为 $Ax_*=(-1,0,8)$，其最小范数解为 $x^\dagger=(2,-2,0)$。噪声是 $(1/2,3,1)$，保留下来的第三路读数噪声 $1$ 除以奇异值 $4$，在解的第一坐标上产生 $1/4$ 的误差。由命题 3.3，并计入 $x_*-x^\dagger$，有
$$
T_1b^\delta-x_*=(1/4,0,0)+(0,2,0)+(0,0,-5).
$$
三项分别是保留方向上的噪声误差、把真实的第二坐标 $-2$ 置零造成的截断偏差，以及本来就不可辨认的零空间分量所造成的误差。它们沿不同坐标轴，彼此正交。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 该矩阵的奇异向量取标准基，三个正奇异值按题设顺序排列，且 $\ker A=\{0\}$。因此 $x^\dagger$ 正是准确数据的最小范数解，可以用命题 3.3。对每个 $k$，最大平方偏差是被删去坐标的幅度上界的平方和；同时，最大平方噪声误差是 $\gamma_k^2/4$。相加得到
$$
\begin{array}{c|c|c|c}
k & B_k^2\text{ 的最大值} & \gamma_k^2/4 &
       \text{最大平方解误差}\\ \hline
0 & 4+1+1/9 & 0 & 46/9\\
1 & 1+1/9   & 1/36 & 41/36\\
2 & 1/9     & 1/4  & 13/36\\
3 & 0       & 4    & 4
\end{array}
$$
取 $x^\dagger=(2,1,1/3)$，可以同时达到所有坐标的幅度上界。对每个 $k\ge1$，再沿第 $k$ 个左奇异方向取范数为 $1/2$ 的噪声，就能同时达到该行的噪声上界。$k=0$ 时噪声不起作用。因此表中不是只有上界，每一行的值都可达到。比较四行可知，$k=2$ 的最大平方误差最小。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 对任一可解数据 $c\in U_r$，有正交分解
$$
\|b^\delta-c\|^2=\|Q_rb^\delta-c\|^2+h^2.
$$
因此距离至少为 $h$，而取 $c=Q_rb^\delta$ 可以达到 $h$。存在符合预算的可解数据，恰好要求 $h\le\delta$。

在这个条件下，上式表明 $\|b^\delta-c\|\le\delta$ 等价于 $\|Q_rb^\delta-c\|\le d$，其中 $d=\sqrt{\delta^2-h^2}$。若 $r>0$，沿 $U_r$ 内任一单位向量从 $Q_rb^\delta$ 移动距离 $d$，得到的 $c$ 仍符合预算，故 $d$ 是最紧上界。若 $r=0$，只有 $c=Q_rb^\delta=0$ 可解，最紧上界为零。

先设 $r>0$。根据命题 3.2，两个准则的通过条件分别为
$$
\begin{aligned}
\text{投影差异准则：}\quad &\rho_k^2\le\tau^2(\delta^2-h^2),\\
\text{总残差准则：}\quad &\rho_k^2\le\tau^2\delta^2-h^2.
\end{aligned}
$$
第二个门槛比第一个大 $(\tau^2-1)h^2\ge0$。两个准则都至少允许 $k=r$，且通过投影门槛的候选也通过总残差门槛，故投影准则选出的最小 $k$ 不小于总残差准则选出的最小 $k$。当 $\tau=1$ 时，两个门槛相同，选出的 $k$ 相同。若 $r=0$，唯一候选 $k=0$ 在两个准则下都通过，结论仍成立。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 对 $A=2I_2$，两个奇异值都是 $2$。可令左右奇异向量都按标准基的第一、第二向量排列，此时 $T_1b=(1,0)^{\mathsf T}$。也可将两边的排列同时交换，此时 $b$ 在第一个左奇异方向上的坐标为零，所以 $T_1b=0$。

一般地，$T_0$ 总是零映射，$T_r$ 由命题 3.2 的唯一最小范数性质确定，二者都与选基无关。若 $0<k<r$ 且 $\sigma_k>\sigma_{k+1}$，由奇异值分解，
$$
A^{\mathsf T}Ax=\sum_{i=1}^r \sigma_i^2\langle x,v_i\rangle v_i.
$$
对任一正特征值 $\lambda$，把特征向量按 $V_r$ 和 $\ker A$ 展开，等式 $A^{\mathsf T}Ax=\lambda x$ 要求零空间分量为零，并且只允许 $\sigma_i^2=\lambda$ 的坐标非零。因此 $V_k$ 恰是特征值不小于 $\sigma_k^2$ 的完整特征子空间之和，与选基无关。命题 3.2 又刻画 $T_kb$ 为 $V_k$ 中唯一的最小残差解，所以 $T_k$ 与选基无关。

反之，若 $0<k<r$ 且 $\sigma_k=\sigma_{k+1}$，把第 $k$ 与第 $k+1$ 个奇异向量对同时交换，仍然得到同一矩阵的有序奇异系统。对用原向量定义的 $b=\sigma_k u_k$，交换前的截断解是 $v_k$；交换后这个数据方向排到第 $k+1$ 位，截断解为零。因此映射确实随奇异基改变。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 由式 (3.5)，对 $\alpha>0$，每个软乘数 $f_i(\alpha)$ 都严格介于 $0$ 和 $1$。在保留的方向上，它与硬乘数 $1$ 不同；在舍弃的方向上，它与硬乘数 $0$ 也不同。由于 $v_i$ 正交归一，两种解相等当且仅当每个正奇异方向上的数据坐标 $\langle b,u_i\rangle$ 都为零。这恰好是 $b\in\ker A^{\mathsf T}$，此时两种解都是零。

假设存在题设的参数列。取 $b=\sigma_1u_1$，它的硬截断解为 $v_1$。软解是 $f_1(\alpha_j)v_1$，因而必须有 $f_1(\alpha_j)\to1$，即 $\alpha_j\to0$。再取 $b=\sigma_{k+1}u_{k+1}$，它的硬截断解为零；但 $\alpha_j\to0$ 意味着 $f_{k+1}(\alpha_j)\to1$，软解反而趋向非零向量 $v_{k+1}$。矛盾，所以不存在这样一列参数。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 两个标准坐标方向就是左右奇异方向，正奇异值分别为 $2$ 和 $1$。由命题 4.2 和式（4.3），
$$
x_\alpha=
\begin{pmatrix}
10/(4+\alpha)\\
2/(1+\alpha)
\end{pmatrix},
\qquad
\rho(\alpha)^2=
\left(\frac{5\alpha}{4+\alpha}\right)^2+
\left(\frac{2\alpha}{1+\alpha}\right)^2.
$$
矩阵值域是 $\mathbb R^2$，所以 $L=0$，而 $U=\sqrt{29}$。预算 $\sqrt2$ 严格介于两者之间，定理 4.4 保证等式只有一个正解。代入 $\alpha=1$，两个平方项都为 $1$，故 $\alpha_*=1$，对应的正则解为 $(2,1)^{\mathsf T}$，可行集合为 $(0,1]$。

若预算为 $0$，由命题 4.3，每个正参数的残差都严格大于 $0$，故可行集合为空，等式无正解。若预算为 $\sqrt{29}$，每个正参数的残差都严格小于预算，故可行集合为 $(0,\infty)$，但等式仍无正解。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 令 $a=(1,2,2)^{\mathsf T}$。因为 $Ax=(x_1-x_2)a$，值域是 $a$ 张成的直线。由 $a^{\mathsf T}b=9$ 和 $\|a\|^2=9$，得到
$$
b_\parallel=a,\qquad b_\perp=b-a=(2,1,-2)^{\mathsf T}.
$$
式（4.2）给出最小残差 $\|b_\perp\|=3$。达到最小值当且仅当 $Ax=a$，也就是 $x_1-x_2=1$。因此所有达到最小值的向量为
$$
x=(1/2,-1/2)^{\mathsf T}+s(1,1)^{\mathsf T},\qquad s\in\mathbb R.
$$
求正则解时可取 $u=a/3$，$v=(1,-1)^{\mathsf T}/\sqrt2$。由 $A=a(1,-1)$，$A$ 在 $v$ 的正交补上为零，并且 $Av=3\sqrt2\,u$。故唯一的正奇异值为 $3\sqrt2$，读数系数为 $u^{\mathsf T}b=3$。代入命题 4.2 得
$$
x_\alpha=\frac{9}{18+\alpha}(1,-1)^{\mathsf T},
\qquad
\lim_{\alpha\downarrow0}x_\alpha=(1/2,-1/2)^{\mathsf T}.
$$
在前面求得的全部最小残差向量中，两项 $(1/2,-1/2)^{\mathsf T}$ 和 $s(1,1)^{\mathsf T}$ 正交，所以范数平方为 $1/2+2s^2$，仅在 $s=0$ 时取最小值。这正是正则解的极限。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 将 $e$ 正交分解成 $e=e_\parallel+e_\perp$，其中 $e_\parallel\in\operatorname{ran}A$，$e_\perp\perp\operatorname{ran}A$。由于 $Ax^\dagger$ 在值域内，$b_\perp=e_\perp$。又因为
$$
\|e\|^2=\|e_\parallel\|^2+\|e_\perp\|^2,
$$
所以 $\|b_\perp\|=\|e_\perp\|\le\|e\|\le\delta$。首尾相等当且仅当两个不等式都取等号：第一个等号要求 $e_\parallel=0$，第二个等号要求 $\|e\|=\delta$。反过来，这两个条件也使 $\|b_\perp\|=\delta$。

记 $L=\|b_\perp\|$、$U=\|b\|$，已有 $L\le\delta$。若 $b_\parallel\ne0$，则 $L<U$。由定理 4.4，$\delta=L$ 时没有可行正参数；$L<\delta<U$ 时，预算等式的唯一正解是最大的可行正参数；$\delta\ge U$ 时，所有正参数都可行，因而没有最大者。若 $b_\parallel=0$，命题 4.3 给出 $\rho(\alpha)=U=L\le\delta$，所以所有正参数都可行。此时预算等式在 $\delta=L$ 时对所有正参数成立，在 $\delta>L$ 时没有正解。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 每个正奇异值对应的左奇异向量 $u_i$ 都在值域内，而 $h$ 与值域正交。因此 $u_i^{\mathsf T}(b+h)=u_i^{\mathsf T}b$。由命题 4.2，对同一个正参数，两组数据得到的 $x_\alpha$ 相同。

分别用 $\rho_b$ 和 $\rho_{b+h}$ 表示两组数据的残差函数。因为 $Ax_\alpha-b$ 在值域内，所以它与 $h$ 正交，得到
$$
\rho_{b+h}(\alpha)^2=\rho_b(\alpha)^2+\|h\|^2.
$$
第一组的残差端点为 $0$ 和 $\|b\|$；第二组的端点为 $\|h\|$ 和 $\sqrt{\|b\|^2+\|h\|^2}$。给定的 $\eta$ 严格处在两组端点之间，由定理 4.4，两组各有一个阈值。设第一组的阈值为 $\alpha_b$，则在这个参数处，第二组的残差是 $\sqrt{\eta^2+\|h\|^2}>\eta$。第二组的可拟合分量仍为非零的 $b$，所以残差严格递增，要把它降到 $\eta$，就必须选比 $\alpha_b$ 小的参数。

若要第二组仍取阈值 $\alpha_b$，新预算必须等于它在此处的残差，即 $\sqrt{\eta^2+\|h\|^2}$。该数严格处在第二组的两个端点之间，因此定理 4.4 保证 $\alpha_b$ 确实是新预算下的唯一阈值。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 由 $L<\eta<U$ 与 $U^2-L^2=\|b_\parallel\|^2$，得到 $0<t<1$，且 $b_\parallel\ne0$，所以至少有一个正奇异值。定理 4.4 给出 $\rho(\alpha_*)=\eta$。在式（4.3）中减去 $L^2$，再除以 $\|b_\parallel\|^2$，可得
$$
t^2=\sum_{i=1}^r w_i
\left(\frac{\alpha_*}{\sigma_i^2+\alpha_*}\right)^2,
\qquad
w_i=\frac{c_i^2}{\|b_\parallel\|^2},\qquad \sum_{i=1}^r w_i=1.
$$
每个权重非负。括号中的比例介于 $\alpha_*/(\sigma_{\max}^2+\alpha_*)$ 与 $\alpha_*/(\sigma_{\min}^2+\alpha_*)$ 之间。将两端平方，夹住这个加权平均，再取非负平方根，得到
$$
\frac{\alpha_*}{\sigma_{\max}^2+\alpha_*}
\le t\le
\frac{\alpha_*}{\sigma_{\min}^2+\alpha_*}.
$$
右边的不等式给出 $t\sigma_{\min}^2\le (1-t)\alpha_*$，左边的不等式给出 $(1-t)\alpha_*\le t\sigma_{\max}^2$。除以 $1-t>0$，就是题设的两侧界。

题设的下界取等号，当且仅当加权平均达到各平方比例的最大值。如果有一个正权重对应的值小于这个最大值，平均就会严格小于最大值；反之，所有正权重都落在最大值上，平均就等于最大值。因此下界取等号当且仅当每个满足 $c_i\ne0$ 的方向都有 $\sigma_i=\sigma_{\min}$。同理，上界取等号当且仅当每个满足 $c_i\ne0$ 的方向都有 $\sigma_i=\sigma_{\max}$，因为这时加权平均达到各平方比例的最小值。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 式 (5.3) 来自目标式配方，不需要独立性。代入本题的对角元和参数，得 $h=(4/5,1/2)$，$g=(4/5,1)$。两个坐标的误差分别为
$$
e_1=-\frac{x_1}{5}+\frac45\eta,\qquad
e_2=-\frac{x_2}{2}+\eta.
$$
逐项平方取期望，利用 $\mathbb E\eta=0$ 和 $\mathbb E\eta^2=1$，得到
$$
\mathbb E(e_1^2+e_2^2)
=\frac{x_1^2}{25}+\frac{x_2^2}{4}+\frac{41}{25}.
$$
而 $e_1+e_2=-x_1/5-x_2/2+(9/5)\eta$，故
$$
\mathbb E(e_1+e_2)^2
=\left(\frac{x_1}{5}+\frac{x_2}{2}\right)^2+\frac{81}{25}.
$$

改用独立副本时，每个坐标的误差分布不变，因此平均平方误差不变。但两坐标误差之和的方差变为 $16/25+1=41/25$：两份零均值噪声的乘积期望因独立而为零。故第二个均方减少 $81/25-41/25=8/5$。区别在于，先把坐标相加再平方会产生坐标之间的交叉项。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 设 $u=\tau^2/s^2$，并用保留比例 $h=s^2/(s^2+\lambda)$ 表示估计。在两个端点分别取 $h=1$ 和 $h=0$。由于 $s>0$，扩展参数区间 $[0,\infty]$ 恰好一一对应保留比例区间 $[0,1]$。由式 (5.4)，并用命题 5.2 和全零估计补上两个端点，
$$
R=(1-h)^2x^2+h^2u.
$$
若 $x^2+u>0$，配方得
$$
R=(x^2+u)\left(h-\frac{x^2}{x^2+u}\right)^2
+\frac{x^2u}{x^2+u}.
$$
平方项恰在 $h=x^2/(x^2+u)$ 时为零，而此值属于 $[0,1]$。因此：

- 若 $x\ne 0$ 且 $\tau^2>0$，唯一最优参数为 $\lambda=s^2u/x^2=\tau^2/x^2$，最小风险为 $x^2u/(x^2+u)$。它严格小于直接求逆的风险 $u$，也严格小于全零估计的风险 $x^2$，因为分母 $x^2+u$ 严格大于其中任一项。
- 若 $x\ne 0$ 且 $\tau^2=0$，唯一最优保留比例为 $1$，即 $\lambda=0$。
- 若 $x=0$ 且 $\tau^2>0$，唯一最优保留比例为 $0$，即 $\lambda=\infty$。
- 若 $x=0$ 且 $\tau^2=0$，风险式的两项均为零，所有参数都最优。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 前三个坐标求逆后的方差分别为 $4/2^2=1$、$1$ 和 $4/1^2=4$。第四个坐标永不保留，恒贡献 $t^2$ 的偏差平方。由式 (5.5)，
$$
\begin{array}{c|rrrr}
k&0&1&2&3\\ \hline
V_k&0&1&2&6\\
R_k(x)&10+t^2&2+t^2&3+t^2&6+t^2
\end{array}
$$
允许按次序在同值处截取时，风险最小的是 $k=1$；预算 $b=1$ 下只有 $k=0,1$ 可行，最大的也是 $k=1$。

只按阈值取坐标时，$\gamma>2$ 给出 $k=0$，$1<\gamma\le 2$ 给出 $k=2$，$0<\gamma\le 1$ 给出 $k=3$。因此允许的截断点中，风险最小的是 $k=2$，而 $b=1$ 时只有 $k=0$ 可行。这一差别来自第一维和第二维的真值不同，但单凭奇异值阈值不能把它们分开。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 由式 (5.3) 和定义 5.3 的零参数约定，对有限的 $\lambda\ge 0$，三个噪声乘子分别为
$$
g_1=\frac{2}{4+\lambda},\qquad
g_2=\frac{1/2}{1/4+\lambda},\qquad g_3=0.
$$
由于 $\sum_i\tau_i^2\le 1$，总方差 $\sum_i g_i^2\tau_i^2$ 不超过 $\max_i g_i^2$。这不是只能逼近的上界：取一个使 $g_i^2$ 最大的坐标，让该坐标的噪声等概率取 $1$ 和 $-1$，其余噪声恒为零，就达到了上界。这些噪声相互独立，且满足输入预算。因此，有限参数下所求的最大方差为
$$
\max\left\{\frac{4}{(4+\lambda)^2},\;
\frac{1/4}{(1/4+\lambda)^2}\right\}.
$$
在 $\lambda=\infty$ 时估计恒为零，最大方差为零。

要使有限参数下的最大方差不超过 $1/4$，两个非负乘子都必须不超过 $1/2$。第一个条件对于所有 $\lambda\ge 0$ 都成立；第二个等价于 $1/4+\lambda\ge 1$，即 $\lambda\ge 3/4$。所以最小参数是 $3/4$。若只用式 (5.7) 最后的统一上界，则 $1/(4\lambda)\le 1/4$ 要求 $\lambda\ge 1$，给出的充分取值更保守。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 由式 (5.1) 和噪声零均值，
$$
\mathbb E y_i^2=s_i^2x_i^2+\tau_i^2.
$$
对固定的 $k$，评分各项的期望为 $\tau_i^2/s_i^2-x_i^2$。求和后由式 (5.5) 得 $\mathbb E C_k=R_k(x)-R_0(x)$。

在给定的单坐标例子中，噪声均值为零，方差为 $4(1/8+1/8)=1$。此时 $y_1=\varepsilon_1$，$C_1=2-y_1^2$。当 $y_1=\pm 2$ 时 $C_1<0$，选 $\widehat k=1$；当 $y_1=0$ 时 $C_1>0$，选 $\widehat k=0$。实际估计在第一种情形等于 $y_1$，在第二种情形等于零。真值为零，所以实际风险为 $4\cdot(1/4)=1$。

另一方面，固定风险表是 $R_0(x)=0$、$R_1(x)=1$，故查表后再平均得到
$$
\mathbb E[R_{\widehat k(y)}(x)]=0\cdot\frac34+1\cdot\frac14=\frac14.
$$
二者不同：选到 $\widehat k=1$ 恰好说明这次噪声取了绝对值最大的读数。固定截断点的风险对所有读数取平均，并没有按这个事件筛过数据。

</div>


## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** $A$ 是先按 $1/j$ 缩放再平移到下一坐标，有限项截断的范数误差为 $1/(N+1)$，故紧。正奇异值为 $\sigma_j=1/j$，右奇异向量是 $v_j=e_j$，左奇异向量是 $u_j=e_{j+1}$；可直接验证 $A^*e_{j+1}=j^{-1}e_j$、$A^*e_1=0$。因此 $\ker A=\{0\}$、$\ker A^*=\operatorname{span}\{e_1\}$，且 $y_\perp=e_1$。

由定理 6.2，最小残差下确界为 $1$，最小二乘解存在当且仅当 $\sum_j j^{2-2p}<\infty$，即 $p>3/2$。这时最小二乘解为 $\sum_j j^{1-p}e_j$，且唯一；由推论 6.5，$R_\alpha y$ 趋于该解。若 $1/2<p\le3/2$，读数仍在 $\ell^2$ 中，但下确界不取到，且 $\|R_\alpha y\|\to\infty$。两种情况下，$A R_\alpha y$ 都趋于 $y-e_1$。本题从来没有精确解，因为读数的第一坐标永远无法由 $A$ 产生。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 矩阵写为 $(1,2)^{\mathsf T}(2,1)$，故唯一正奇异值为 $5$，可取左右奇异向量
$$
u=(1,2)^{\mathsf T}/\sqrt5,\qquad v=(2,1)^{\mathsf T}/\sqrt5.
$$
读数系数 $c=\langle y,u\rangle=11/\sqrt5$，所以 $y_\parallel=(11/5)(1,2)^{\mathsf T}$，$y_\perp=(4,-2)^{\mathsf T}/5$。最小残差范数为 $2/\sqrt5$，而最小范数解与正则解分别为
$$
x^\dagger=\frac{c}{5}v=\frac{11}{25}(2,1)^{\mathsf T},\qquad
R_\alpha y=\frac{5c}{25+\alpha}v=\frac{11}{25+\alpha}(2,1)^{\mathsf T}.
$$
核对时，$A^*A=\begin{pmatrix}20&10\\10&5\end{pmatrix}$，它将 $(2,1)^{\mathsf T}$ 乘以 $25$；$A^*y=(22,11)^{\mathsf T}$。所以所写的 $R_\alpha y$ 确实解正规方程 $(A^*A+\alpha I)x=A^*y$，且令 $\alpha\downarrow0$ 得所写的 $x^\dagger$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 对任意 $x$，$R_\alpha A x$ 和 $P x$ 在核空间的坐标都为零；在第 $j$ 个正奇异方向，两者之差是 $-\alpha/(\sigma_j^2+\alpha)$ 乘以 $\langle x,v_j\rangle$。该系数有统一上界 $1$，且对每个固定的 $j$ 趋于零。由 $\sum_j|\langle x,v_j\rangle|^2<\infty$，先截尾后取极限，即得强收敛。

若有有限多个正奇异值，最大系数的绝对值为 $\alpha/(\sigma_{\min}^2+\alpha)\to0$；若没有正奇异值，差算子恒为零。因此有限秩情形在算子范数下收敛。若秩无限且 $\alpha>0$ 固定，$\sigma_j\to0$ 令这些系数的绝对值趋于 $1$。差算子的范数不超过 $1$，而单位向量 $v_j$ 给出任意接近 $1$ 的下界，故 $\|R_\alpha A-P\|=1$。这个上确界不必在某个坐标上达到。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 设 $B^*x=z$。把 $y$ 取在 $\ker A^*$，则 $By=0$，故 $z\perp\ker A^*$，即 $z\in\overline{\operatorname{ran}A}$。再取 $y=u_j$，它属于 $\operatorname{ran}A$，且 $Bu_j=v_j/\sigma_j$，所以
$$
\langle u_j,z\rangle=\frac{\langle v_j,x\rangle}{\sigma_j}.
$$
由 Bessel 不等式，这是平方可和的序列。因此 $x\in\operatorname{dom}B^*$ 必须满足 $\sum_j|\langle x,v_j\rangle/\sigma_j|^2<\infty$。

反过来，若这条条件成立，取 $z=\sum_j(\langle x,v_j\rangle/\sigma_j)u_j$。任取 $y\in\operatorname{dom}B$，利用 $By=\sum_j(\langle y,u_j\rangle/\sigma_j)v_j$ 及 $z\perp\ker A^*$，逐坐标内积给出
$$
\langle By,x\rangle_X
=\sum_j\frac{\langle y,u_j\rangle\langle x,v_j\rangle}{\sigma_j}
=\langle y,z\rangle_Y.
$$
这两个内积中的级数都由 Cauchy–Schwarz 不等式保证收敛。因此所述条件也是充分条件，并给出了 $B^*x$ 的公式。

$A^*$ 的奇异系统交换了 $u_j,v_j$，仍用同样的 $\sigma_j$；在 $\ker A^*$ 上为零。由其有限项截断在范数下收敛可知 $A^*$ 也紧。把定理 6.2 用于 $A^*$，得到 $(A^*)^\dagger$ 的定义域为满足上面同一平方可和条件的 $x$，并且所得公式也正是 $z$。故两个算子及其定义域相同。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 对 $L^2(0,1)$ 单位球中的 $f$，$Af$ 连续且
$$
|Af(t)|\le1,\qquad |Af(t)-Af(s)|\le |t-s|^{1/2}.
$$
这两式来自作用在积分区间上的 Cauchy–Schwarz 不等式，说明像族在 $C([0,1])$ 中一致有界且等度连续。由 Arzelà–Ascoli 定理，其任意序列有一致收敛子列，因而在 $L^2(0,1)$ 中也收敛，所以 $A$ 紧。Fubini 换序给出
$$
(A^*g)(s)=\int_s^1g(t)\,dt.
$$
换序合法，因为 $|f(s)g(t)|$ 在单位方形可积：两因子在有限测度上都为 $L^1$。

若 $A^*A f=\sigma^2 f$ 且 $\sigma>0$，记 $G=A^*A f$。两次原函数的关系给出 $G'=-Af$、$G''=-f$，边界为 $G(1)=0$、$G'(0)=0$。因此 $f''=-\sigma^{-2}f$，$f(1)=0$、$f'(0)=0$。这些等式起初按弱导数理解，但 $G'$ 连续，$f=G/\sigma^2$ 连续，故 $G''=-f$ 也有连续代表，可按普通二阶常微分方程处理。非零解是 $t\mapsto\cos(t/\sigma)$ 的倍数，且 $\cos(1/\sigma)=0$。所以令 $\kappa_j=(j-\tfrac12)\pi$，可能的正奇异值为 $\sigma_j=1/\kappa_j$。

反过来，取
$$
v_j(t)=\sqrt2\cos(\kappa_j t),\qquad
u_j(t)=\sqrt2\sin(\kappa_j t).
$$
二者范数均为 $1$，直接积分得 $Av_j=\sigma_j u_j$、$A^*u_j=\sigma_jv_j$（后一式用到 $\cos\kappa_j=0$），因此每个候选都出现且由二阶方程知重数为一。原函数的弱导数关系也说明 $\ker A=\ker A^*=\{0\}$；结合定理 6.1，这些就是各自的完备奇异组。右组在 $t=0$ 处各取 $\sqrt2$，左组则各取零；连续函数不能只在这一点不同而几乎处处相同。因此左右不是同一组函数，并非同一算子逐坐标相乘的情形。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 由奇异系统，
$$
A^*z=\sum_j\sigma_j\langle z,u_j\rangle v_j.
$$
取 $w=\sum_j\langle z,u_j\rangle v_j$，则 $\|w\|^2=\sum_j|\langle z,u_j\rangle|^2\le\|z\|^2$，且 $S^{1/2}w=A^*z$。反过来，对任意 $w\in X$，令 $z=\sum_j\langle w,v_j\rangle u_j$，同样收敛且给出 $A^*z=S^{1/2}w$，所以两个值域相等。若 $x^\dagger=A^*z$，可在定理 7.2 中取 $\nu=1/2$、$R=\|z\|>0$，对应的常数 $c_{1/2}=1/2$。取 $\alpha=\delta/\|z\|$，有
$$
\|R_\alpha y^\delta-x^\dagger\|
\le \frac{\delta}{2\sqrt{\alpha}}+\frac{\|z\|\sqrt{\alpha}}2
=\sqrt{\delta\|z\|}.
$$

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 由 $x^\dagger=S w$ 和式（6.4），
$$
\frac{x^\dagger-R_\alpha A x^\dagger}{\alpha}
=\sum_j\frac{\lambda_j}{\lambda_j+\alpha}\langle w,v_j\rangle v_j
=R_\alpha A w.
$$
练习 6.3 的强收敛给出所求极限。若 $x^\dagger\ne0$，则 $w$ 不会全在 $\ker A$ 中，故投影 $P_{(\ker A)^\perp}w$ 的范数严格大于零。于是准确数据的偏差范数除以 $\alpha$ 趋于这个正数；偏差不但为 $O(\alpha)$，对这份固定非零真解也不是 $o(\alpha)$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 在下标 $m$ 处，$\sigma_m=2^{-m}$，且 $R\sigma_m^{2\nu+1}=R\sigma_m^2=\delta$，所以式（7.4）给出任何重建规则的误差至少为 $R\sigma_m^{2\nu}=R\,2^{-m}$。另一方面，取 $\alpha=\delta/R=4^{-m}$，由于 $\nu=1/2$ 且 $c_\nu=1/2$，式（7.2）给出
$$
\mathfrak E_\delta(R_\alpha)\le\frac{\delta}{2\sqrt{\alpha}}+\frac{R\sqrt{\alpha}}2
=R\,2^{-m}.
$$
因此在这些噪声水平下，所有重建规则中最小的最大误差正是 $R\,2^{-m}$，并由上述 Tikhonov 参数达到。下界中的两个真解在读数为零时就已给出最坏情形：$R_\alpha 0=0$，离它们各自都恰好这个距离。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 在保留坐标上，误差来自 $C_\tau\eta$；在丢弃坐标上，误差为 $-S^\nu w$ 的对应坐标，二者正交。分别用保留集上最大的噪声放大倍数 $1/s_+$ 和丢弃集上最大的解系数 $s_-^{2\nu}$，得到
$$
\|C_\tau(AS^\nu w+\eta)-S^\nu w\|^2
\le\delta^2/s_+^2+R^2s_-^{4\nu}.
$$
若两个集合都非空，令 $w$ 沿达到 $s_-$ 的右奇异向量、长度 $R$；让 $\eta$ 沿达到 $s_+$ 的左奇异向量、长度 $\delta$。取 $w$ 与取 $\eta$ 没有相互限制，故两项同时达到上界。紧性使保留集有限，非空的丢弃集也有最大奇异值，因为序列按非增排列。若没有保留项，$C_\tau=0$，噪声项自然消失；若没有丢弃项，偏差为零。这与约定完全一致。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 取阈值 $\tau=s_j$，因 $\sigma_{j+1}<s_j<\sigma_j$，它恰保留前 $j$ 项。由练习 7.4，或者直接分别估计两项，
$$
\mathfrak E_{\delta_j}(C_{s_j})\le R\sigma_{j+1}^{2\nu}+\frac{\delta_j}{\sigma_j}.
$$
在这些噪声水平，$R^{1/(2\nu+1)}\delta_j^{2\nu/(2\nu+1)}=R s_j^{2\nu}$。将上式除以这个量，得到上界
$$
\left(\frac{\sigma_{j+1}}{s_j}\right)^{2\nu}
+\frac{s_j}{\sigma_j}
=\left(\frac{\sigma_{j+1}}{\sigma_j}\right)^\nu
+\left(\frac{\sigma_{j+1}}{\sigma_j}\right)^{1/2}.
$$
因为 $\sigma_{j+1}/\sigma_j=2^{-2^j}\to0$，所以上界趋于零，得到所需小 $o$。因此不能删去式（7.5）的谱间距下界，就仍宣称对所有充分小的 $\delta$ 都有同一个正倍数的下界。这没有违反式（7.4）：它在具体奇异值处给出下界，却不保证每个给定噪声尺度附近都恰有一个奇异值。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 第一步 $x_1^\delta=A^*y^\delta=(1,1/4)$，残差为 $(0,15/16)$。再加 $A^*(0,15/16)=(0,15/64)$，所以 $x_2^\delta=(1,31/64)$。一般由式（8.2），残差是 $(0,(15/16)^k)$（$k\ge1$）。第一个方向的 $\lambda=1$ 使残差乘子为零，一步就修好；第二个方向的 $\lambda=1/16$ 使乘子接近一，需要许多步才明显消掉。同样的步数不对应每个方向上相同的恢复比例。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** $T=AA^*=\operatorname{diag}(1,1/4,0)$，所以 $k\ge1$ 时，残差由式（8.2）给为 $(0,(3/4)^k b,c)$，其范数趋于 $|c|$。第三个输出坐标与所有可达读数正交，伴随 $A^*$ 在此方向严格为零；改变参数从一开始就不能影响第三个读数。这一块不拟合不是把迭代次数用少了，而是模型能产生的读数本来不包含这个方向。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** $\nu=1/2$ 时，式（8.4）是 $C_{1/2}R t^{-1/2}+\delta t^{1/2}$，其中 $t=k\omega$。两项相等当且仅当 $t=C_{1/2}R/\delta$，此时每一项是 $\sqrt{C_{1/2}R\delta}$。选 $k$ 为 $t/\omega$ 的向上取整，若 $\delta$ 足够小以致 $t\ge\omega$，实际尺度在 $[t,2t]$ 中，偏差不会增大，噪声项最多额外乘 $\sqrt2$，因而 $\delta^{1/2}$ 的幂次保持不变。把整数步数当成一个可近似连续的尺度，只在这个向上取整误差受控的范围内才合适。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 噪声平方范数是 $\delta^2\sum_{j\ge1}2^{-j}=\delta^2$。各个坐标的迭代解为
$$
x_{k,j}^\delta
=\big(1-(1-\omega 4^{-j})^k\big)\delta\,2^{j/2}.
$$
每个固定 $j$ 上，这个值从零单调增加到 $\delta\,2^{j/2}$；极限的平方和为无穷。对所有坐标的非负平方和用单调收敛，得到 $\|x_k^\delta\|^2\to\infty$。对每个有限步它仍属于 $\ell^2$，由式（8.3）可控制其范数。这正说明逐个坐标的数值收敛不保证全空间解的范数收敛。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 标量迭代从零出发给 $x_k^\delta=1-(1-\omega)^k$，残差为 $(1-\omega)^k$。在 $\omega=3/2$ 时余量为 $(-1/2)^k$，符号交替而绝对值趋零，仍收敛于一；在 $\omega=3$ 时余量为 $(-2)^k$，符号交替且绝对值发散。取 $\omega\le1$ 使这个例子及一般非负谱上都没有负残差乘子，便于控制过滤过程中的单调性与简单上界。它足够保证本文的结论，但在标量例中不是收敛的必要条件。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 此处 $T=\operatorname{diag}(1,0)$，所以第 $k$ 步残差为 $(2^{-k},\delta)$，范数是 $\sqrt{2^{-2k}+\delta^2}$。它渐近趋于 $\delta$，但每个有限 $k$ 都严格大于 $\delta$。因此若 $\tau=1$ 则没有一步通过停止门槛。若 $\tau>1$，条件等价于 $2^{-k}\le\delta\sqrt{\tau^2-1}$；右端严格为正，足够多步必达到。这里真正无法拟合的是垂直于像空间的噪声，给它留下严格的预算余量正是使用 $\tau>1$ 的原因。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 残差仅在第二个坐标非零，范数为 $(3/4)^k$，门槛为 $2(1/4)=1/2$。因 $(3/4)^2=9/16>1/2$，$(3/4)^3=27/64<1/2$，第一次停在 $k_\delta=3$。输出的第二坐标为 $[1-(3/4)^3]/(1/2)=37/32$，第一坐标为零。真数据 $(0,3/4)$ 与观测差的范数正好为 $1/4$，真解为 $(0,3/2)$，所以参数误差是 $|37/32-3/2|=11/32$。残差已低于门槛并不意味着参数误差正好等于噪声预算，二者处于不同空间。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 若 $v=a v_j$，其中 $v_j$ 单位且 $S v_j=\lambda_j v_j$、$\lambda_j>0$，左端是 $|a|\lambda_j^\nu$，右端为
$$
(|a|\lambda_j^{\nu+1/2})^\theta |a|^{1-\theta}
=|a|\lambda_j^{\theta(\nu+1/2)}
=|a|\lambda_j^\nu .
$$
这使用了 $\theta(\nu+1/2)=\nu$。单方向上插值恰好取等，因为所有系数的比值在同一个谱点决定；多方向求和时才用 Hölder 作上界。若任意改变 $\theta$，就会把小奇异值的幂写成另一个指数，不能再复用同一个插值恒等式。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 真解为零且 $y^\delta$ 在 $\ker A^*$，故初始残差本来就不超过 $\delta<\tau\delta$，立即在 $k=0$ 停止，输出零解。事实上 $A^*y^\delta=0$ 且所有迭代始终为零，所以即使继续算也不会改变读数。若预算被误报为 $\delta<d_0/\tau$，每一步的残差范数都恒为 $d_0>\tau\delta$，因此永远不满足门槛。这并不是定理 9.1 的反例，因为该定理要求实际噪声确实不超过已报预算。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** $x^\dagger$ 的平方和为 $\sum_{j\ge1}1/[j\log^2(j+1)]$，由积分比较收敛；将它送入有界对角算子 $A$ 就得到真实可解的 $y^\dagger$。若满足指数 $\nu>0$ 的源条件，则第七章的坐标刻画要求
$$
\sum_{j\ge1}\frac{|x^\dagger_j|^2}{\sigma_j^{4\nu}}
=\sum_{j\ge1}\frac{j^{4\nu-1}}{\log^2(j+1)}<\infty.
$$
但对 $j$ 充分大，$\log^2(j+1)\le j^{2\nu}$，故尾项从下方不小于 $j^{2\nu-1}$，其级数发散。定理 9.2 在没有源条件时也适用，因此停止的解仍趋于 $x^\dagger$；式（9.6）却不能代入任何正的源指数为它提供那条幂次上界。一致性与具有固定速度的收敛是不同的承诺。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 数据平方范数 $9+1/4>5/4=(\tau\delta)^2$，所以求活动分支。对任意 $x$，残差平方为 $9(x-1)^2+1/4$，在 $x=1$ 取到最小值 $1/4$，残差下限为 $1/2$。正则化曲线只能在 $\alpha\downarrow0$ 时到该下限。达到预算时第一方向上要保留的残差是 $\sqrt{5/4-1/4}=1$。因此 $3\alpha/(9+\alpha)=1$，给出 $\alpha=9/2$；估计 $x_\alpha^\delta=9/(9+\alpha)=2/3$。代回 $Ax_\alpha^\delta=(2,0)$，残差范数确为 $\sqrt5/2$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 取 $A:\mathbb R\to\mathbb R^2,\ Ax=(x,0)$，$x^\dagger=1$、$y=(1,0)$、$\delta=1/2$，读数 $y^\delta=(1,1/2)$。真实噪声恰为 $\delta$，$\|y^\delta\|=\sqrt5/2>\delta$。但是
$$
D_\delta(\alpha)^2=\left(\frac{\alpha}{1+\alpha}\right)^2+\frac14>\frac14
\qquad(\alpha>0).
$$
预算和正则化曲线在 $\alpha=0+$ 的下端点相等，而曲线在正半轴上严格位于它上方。取 $\tau>1$ 正是为了不让预算卡在这个不可达端点。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 两个分支都满足 $\|\widehat x^\delta\|\le\|x^\dagger\|$：活动分支由目标函数比较推出，零估计分支显然。令 $e=\widehat x^\delta-x^\dagger$，则
$$
\|e\|^2
\le -2\operatorname{Re}\langle x^\dagger,e\rangle
\le 2\|v\|\,\|Ae\|.
$$
第二步用了 $x^\dagger=A^*v$ 和 Cauchy–Schwarz。两分支都满足 $\|A\widehat x^\delta-y^\delta\|\le2\delta$，与 $\|y^\delta-y\|\le\delta$ 合并，给出 $\|Ae\|\le3\delta$。所以误差平方不超过 $2\cdot4\cdot3\delta=24\delta$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 当 $(\tau+1)\delta<\|y\|$ 时，$\|y^\delta\|\ge\|y\|-\delta>\tau\delta$，故最终必须求根。反设某列噪声趋零时所选参数仍有 $\alpha\ge\varepsilon>0$。记 $R_\varepsilon$ 为把读数映到 $y^\delta-Ax_\varepsilon^\delta$ 的线性算子；由第 10.1 节的乘子，$\|R_\varepsilon\|\le1$。对精确非零 $y$，至少一个 $v_j$ 系数非零，并且相应残差乘子 $\varepsilon/(t_j+\varepsilon)>0$，故 $\|R_\varepsilon y\|>0$。由单调性和范数界，
$$
\tau\delta\ge \|R_\varepsilon y^\delta\|\ge \|R_\varepsilon y\|-\delta,
$$
不可能沿该列成立。故 $\alpha\to0$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 将例 10.5 的两项残差平方和除以 $\delta_j^2$，有
$$
\left(\frac{a_j}{1+\delta_j a_j}\right)^2
+\left(\frac{a_j}{1+a_j}\right)^2=\tau^2.
$$
由例中参数界，$a_j\le2\tau$ 对充分大 $j$ 成立。任何收敛子列的极限 $a\ge0$ 满足题给方程；左端在非负半轴连续严格递增，从零趋于无穷，所以只有一个这样的 $a$，且为正。故整列收敛。误差的第零方向分量绝对值是 $\alpha/(1+\alpha)\le\tau\delta_j$，第 $j$ 方向分量是 $\sqrt{\delta_j}/(1+a_j)$。正交计算得
$$
\lim_{j\to\infty}\frac{\|\widehat x^{\delta_j}-x^\dagger\|}{\sqrt{\delta_j}}
=\frac1{1+a}.
$$

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 这里 $T=\operatorname{diag}(4,1/4)$。第一次校正是
$$
(T+I)^{-1}A^*y^\delta
=(8/5,\,2/5).
$$
重新读数为 $(16/5,1/5)$，残差 $(4/5,4/5)$。作用同一校正算子得到增量 $(8/25,8/25)$。故 $x_{2,\alpha}^\delta=(48/25,18/25)$，重新读数 $(96/25,9/25)$，数据残差为 $(4/25,16/25)$。用乘子复核，两方向留下的读数比例分别是 $(1/5)^2$ 与 $(4/5)^2$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 同一数据比例要求 $\beta/(t+\beta)=\alpha^2/(t+\alpha)^2$。通分消去 $\beta\alpha^2$ 且约去 $t>0$，得 $\beta(t+2\alpha)=\alpha^2$，唯一解为 $\beta=\alpha^2/(t+2\alpha)$。它在 $t>0$ 上严格递减，所以两个不同正谱值给出不同 $\beta$。在每个奇异方向分别取仅该方向非零的数据即可测试乘子相等，故不会有在所有数据上相同的单次参数。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 把 $v=t/\alpha$ 代入；只需极大化 $v^\nu/(1+v)^m$。对数导数为
$$
\frac{\nu}{v}-\frac{m}{1+v}
=\frac{\nu-(m-\nu)v}{v(1+v)}.
$$
当 $0<\nu<m$ 时，导数在 $v=\nu/(m-\nu)$ 之前为正、之后为负，给出唯一最大点 $t=\alpha\nu/(m-\nu)$，最大值
$$
\alpha^\nu\frac{\nu^\nu(m-\nu)^{m-\nu}}{m^m}.
$$
当 $\nu=m$ 时为 $\alpha^m(v/(1+v))^m$，在整个正半轴严格增，以上确界 $\alpha^m$ 为无穷远端点极限，未在有限 $t$ 取到。若只看一个有界离散谱，须按照实际谱点重新比较。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 固定任一 $t_j>0$，此时 $q_{\alpha,m}(t_j)=(\alpha/(t_j+\alpha))^m\to0$；且每个平方偏差项可被 $|\langle x^\dagger,u_j\rangle|^2$ 控制，后者求和有限。受控收敛给出范数收敛。另一方面，第 $m$ 步数据到参数映射作用在单位向量 $v_j$ 上的输出范数是 $(1-q_{\alpha,m}(t_j))/s_j$，随 $m$ 递增到 $1/s_j$。任取 $M>0$，紧算子无限秩使我们可以先选 $s_j<1/(2M)$，再取足够大的 $m$ 使 $1-q_{\alpha,m}(t_j)>1/2$，从而映射范数大于 $M$。无噪声结论针对来自同一真解的固定读数，而算子范数对所有单位数据取上确界，量词不同。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 大 $j$ 时 $\|y^{\delta_j}\|\ge1>\tau\delta_j$。活动分支的残差总范数为 $\tau\delta_j$，第零方向的残差不超过它，故
$$
\left(\frac{\alpha}{1+\alpha}\right)^m\le\tau\delta_j
=\tau t_j^m.
$$
取 $m$ 次方根、解出 $\alpha$，当 $\tau^{1/m}t_j\le1/2$ 时得到 $\alpha\le C t_j$，可取 $C=2\tau^{1/m}$。公式 11.1 给出第 $j$ 方向的误差绝对值
$$
\bigl[1-q_{\alpha,m}(t_j)\bigr]\frac{\delta_j}{\sqrt{t_j}}
\ge
\left[1-\left(\frac{C}{1+C}\right)^m\right]\delta_j^{1-1/(2m)}.
$$
方括号是正常数。这条下界与定理 11.4 在 $\nu=m-1/2$ 的指数 $2\nu/(2\nu+1)=1-1/(2m)$ 一致。真解 $e_0$ 实际满足所有正阶源条件，所以即使真解比端点更光滑，也不能从该规则得到对所有允许噪声的更高幂次。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 设该向量上的真解坐标为 $x_1$。先验要求 $|x_1|\le R s^{2\nu}$，隐藏要求 $s|x_1|\le\delta$，所以
$$
M(\delta)=\min\{R s^{2\nu},\delta/s\}.
$$
对应折线先以斜率 $s^{4\nu}/s^{4\nu+2}=1/s^2$ 从原点上升，然后水平在 $s^{4\nu}$。在 $\zeta=\delta^2/R^2$ 代入再开方，恰是同一表达式。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 两个横坐标是 $1$ 与 $1/16$。为平均到 $1/4$，强方向权重 $q_1=(1/4-1/16)/(1-1/16)=1/5$，弱方向 $q_2=4/5$。取 $w=(1/\sqrt5,2/\sqrt5)$，则 $T^{1/2}$ 逐项乘以奇异值 $1,1/2$，得到 $x=(1/\sqrt5,1/\sqrt5)$。于是 $\|w\|^2=1$；而 $Ax$ 在左奇异坐标为 $(1/\sqrt5,1/(2\sqrt5))$，平方范数是 $1/5+1/20=1/4$。两预算都取等号，$\|x\|^2=2/5$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 此时 $\zeta=t_j^{2\nu+1}=c_j$，折线恰过 $(c_j,b_j)$，故 $M(\delta)=R\sqrt{b_j}=R t_j^\nu$。取 $w=Ru_j$ 即可达到：实际读数的范数 $R s_j t_j^\nu$ 就等于给定 $\delta$。经过这个节点的任一可用支撑线，仍把所有组合的纵坐标挡在 $b_j$ 以下，所以混入别的方向不能超过它。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 令 $q=c_-/c_+$。因为 $c_-^\gamma\ge c_+^{\gamma-1}c_-$，经过两端的直线斜率
$$
\frac{c_+^\gamma-c_-^\gamma}{c_+-c_-}\le c_+^{\gamma-1}.
$$
因此 $L(\zeta)\le c_-^\gamma+c_+^{\gamma-1}\zeta$。除以 $\zeta^\gamma$，再用 $\zeta=c_+\sqrt q$，得到
$$
\frac{L(\zeta)}{\zeta^\gamma}
\le q^{\gamma/2}+q^{(1-\gamma)/2}.
$$
只要谱具有趋于零的这种相邻比值，便可在相应噪声水平上令这个上界趋零。连续幂律上界在这些空档中不反映最紧的误差。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 最小正横坐标是 $s_{\min}^{4\nu+2}$，对应纵坐标 $s_{\min}^{4\nu}$。当 $0\le\delta\le R s_{\min}^{2\nu+1}$ 时，$\zeta$ 在这一点与原点之间或其端点上，折线斜率 $1/s_{\min}^2$。由 (12.2) 有 $M(\delta)^2=\delta^2/s_{\min}^2$，开方即得。超过这个区间，不能再假定线段仍然是第一条。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 当前两个谱点为 $(1,1),(1/16,1/4)$，支持线给 $r=1/5,\ell=4/5$。按 (13.3) 且 $\nu=1/2$，乘子为 $\ell s^3/(r+\ell s^4)$；代 $s=1,1/2$，分别为 $4/5,2/5$。因此读数 $(1,1)$ 映到 $(4/5,2/5)$。$\zeta=1/4$，最大误差平方 $r+\ell\zeta=2/5$，范数误差为 $\sqrt{2/5}$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** $\zeta$ 位于原点与最小谱点之间，故 $r=0,\ell=1/s_{\min}^2$。式 (13.3) 在所有正方向化为 $1/s_j$。由于最小奇异值严格正，且正谱空间是有限维，伪逆的最大放大倍数就是 $1/s_{\min}$，所以同一噪声预算下的误差上界是 $\delta/s_{\min}$。最弱方向可吸收的真信号仍在先验球中，给出相同的零读数下界。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 全保留没有偏差，但把弱方向的噪声放大两倍，最大误差是 $2\delta=1$。都不保留则输出零，强方向的先验半径为一，因此最大误差也是一。只保留强方向的误差由强向的噪声（最多 $1/2$）与被丢弃的弱信号（最多 $1/2$）正交组成；噪声和先验可以独立使用各自预算，使这两个界同时取等号，所以最大误差为 $\sqrt{1/2}$。三者都大于 $\sqrt{2/5}$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 正点依次是 $(1/256,1/16),(1/16,1/4),(1,1)$。$\zeta=1/16$ 恰为中点的横坐标。左段支撑线给 $(r,\ell)=(1/20,16/5)$，右段为 $(1/5,4/5)$。例如在最强方向 $s_1=1$，式 (13.3) 给 $\ell/(r+\ell)$，前者为 $64/65$、后者为 $4/5$，两估计确实不同。但支撑线在当前节点都给 $1/4$，所以最大误差均为 $1/2$。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 因 $AT^\nu w$ 垂直于 $\ker A^*$，写 $y=y_\parallel+y_\perp$ 后，目标函数只额外加常数 $\ell\|y_\perp\|^2$，故极小点不变。真解信号从不进入 $y_\perp$；在整个模型的固定预算下，正交噪声最多占用部分预算，不会使有效方向的噪声超过 $\delta$，上界仍成立。反过来，原来的零读数下界可取 $y_\perp=0$，所以整个模型的精确最小最大值也不能因允许这类冗余噪声而改变。若已固定观测到某个非零 $y_\perp$，是另一个条件化问题，有效预算可更小。

</div>


## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 反解系数为 $(2,1/4,3)$。与 $m=0$ 比较时，最大的扣噪声后差异来自保留三项，等于 $\sqrt{209}/4-1$。若 $m=1$，最大差异仍来自保留三项，等于 $\sqrt{145}/4-1$；加上 $e_1=1/4$，得 $\sqrt{145}/4-3/4$。若 $m=2$，相差只有第三项，得分为 $3-1+1/2=5/2$。若 $m=3$，余量为零，得分为一。这四个得分中最后一个最小，故这次保留三项。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 若 $m<j$，所有 $\widehat x_m$ 都是零；把比较编号推进到 $j$ 时第一次出现系数 $c/\sigma_j$。更后面的估计不变而 $e$ 不减，所以 $m<j$ 的余量统一为 $(|c|/\sigma_j-e_j)_+$，这些候选的最小得分在 $m=0$。而 $m\ge j$ 时余量为零，最小得分在 $m=j$，等于 $e_j$。因此当 $|c|>2\delta$ 时选 $j$，否则选零阶。临界 $|c|=2\delta$ 时两得分相同，按最小编号规则选零阶。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** $B_0=B_1=\delta/\sqrt\epsilon$，$B_2=0$，而 $e_0=0,e_1=\delta,e_2=\delta/\epsilon$。所以第一个交叉编号是二，其噪声上界 $e_2$ 与 $\min_m(B_m+e_m)=\delta/\sqrt\epsilon$ 的比为 $1/\sqrt\epsilon$，可以任意大。但这只比较上界，并不证明对任何实际的噪声都达到它。如果实际噪声为零，第二阶甚至恰好恢复真解。例子说明的是：不能用第一个交叉处的噪声上界，在不加谱间距条件下替代逐实例的比较量。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 逐项用 $j^{2s}\ge(m+1)^{2s}$（$j>m$），得 $B_m\le R(m+1)^{-s}$。另一方面 $e_m=\delta m^p$。在（14.3）中取 $m$ 为 $(R/\delta)^{1/(s+p)}$ 附近的可用整数，二者都不超过 $C_{p,s}R^{p/(s+p)}\delta^{s/(s+p)}$。所以选中的估计满足此阶，不需要实际知道 $s$ 来运行规则。若候选上限 $M$ 不够，还是原来的逐实例界有效，而这个平衡编号给的阶未必可用。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 改取 $e_0=0$ 及 $e_m=(\sum_{j\le m}(d_j/\sigma_j)^2)^{1/2}$。前缀反解噪声范数由逐项界和平方求和不超过 $e_m$；估计之差的噪声只在新增那一段，也不超过包含它的前缀界。因此（14.1）继续成立。当所有 $d_j=\delta$ 且 $\sigma_j=j^{-p}$，由积分或比较末半段，$\sum_{j\le m}j^{2p}$ 与 $m^{2p+1}$ 同阶，故 $e_m$ 与 $\delta m^{p+1/2}$ 同阶，比原 $\ell^2$ 噪声约束下的 $\delta m^p$ 多一个 $\sqrt m$。两种噪声约束本身不是同一个条件。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 这时 $S_m=V_m=m$、$A_m^{\rm w}=1$，所以 $e_m^2=\delta^2(m+2\sqrt{mt}+2t)$。一个固定 $m$ 的噪声平方和期望为 $\delta^2 m$；阈值多出的两项是为同时压住上尾，不是把噪声均值估得更大。当 $m$ 大于 $t$ 时，额外项仍不超过与期望同阶的量。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 条件给 $S_M\le2a_M$，又因为 $a_j\le a_M$，有 $V_M\le a_M S_M\le2a_M^2$，而 $A_M^{\rm w}=a_M$。代入（15.2）就是所给上界。即使有很多坐标，其平方噪声期望也只在 $a_M$ 的固定倍数内；最弱观测方向上的反解放大占主导，不能按每个坐标都有最大权来估计。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 第 $m$ 个前缀失败概率至多 $e^{-t_m}=6\alpha/(\pi^2 m^2)$。这些数加总为 $\alpha$，故可数并集界给联合成功概率至少 $1-\alpha$。取任意有限的候选范围，从零阶到该范围的末端，使用对应的 $e_m$。因为 $t_m$ 和权统计量都不减，门槛仍不减；在联合成功事件上，（14.1）对所有这些前缀及新增段都成立，故可逐范围使用（14.3）。同一联合事件可支撑多个候选范围的比较，不必为每个范围重新分配失败概率。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** $s+p+1/2=7/2$，故比较编号可取 $m_*=\lceil\delta^{-2/7}\rceil$。当 $\delta$ 小到足够时，它不超过 $M$，而 $t=\log(M/\alpha)$ 与 $\log(1/\delta)$ 同阶，增长慢于 $\delta^{-2/7}$，故 $m_*\ge t$。于是由（15.4），在概率至少 $1-\delta$ 下，误差是 $O(\delta^{4/7})$。也可直接看出 $m_*^{-2}$ 和 $\delta m_*^{3/2}$ 都是这个阶。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 固定 $b\ge0$，令 $E$ 以概率 $0.95$ 取零、以概率 $0.05$ 取 $L>b$。给定的概率界成立，但 $\mathbb E[E]=0.05L$，可随 $L$ 任意大。要从高概率界得到期望界，需要对失败事件上的误差大小或整条尾概率作另外估计，进而控制 $\int_0^\infty\Pr(E>u)\,du$ 的尾端。（15.3）本身不包含这一步。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** 零数据的兼容信号恰为 $|x|\le\min(R,\delta/|a|)$，故 $e_\delta=\min(R,\delta/|a|)$。若 $\delta/|a|\le R$，取 $\widehat L(y)=y/a$，误差为噪声除以 $a$；若 $\delta/|a|\ge R$，取恒零规则，最大误差为 $R$。在等值时两者都最优。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** 由对称性，求 $x_1+x_2$ 的最大值即可。给定 $x_1\in[0,\min(1,\delta)]$，最佳 $x_2=\sqrt{1-x_1^2}$；负的 $x_1$ 改成正的只会增加目标。该函数在 $x_1=1/\sqrt2$ 前递增，之后递减，所以当 $\delta<1/\sqrt2$，$e_\delta=\delta+\sqrt{1-\delta^2}$，否则为 $\sqrt2$。前一种情形取 $g=1-\delta/\sqrt{1-\delta^2}>0$。此时 $\|\ell-A^*g\|=\sqrt{(1-g)^2+1}=1/\sqrt{1-\delta^2}$，代入 (16.1) 正好得到 $\delta+\sqrt{1-\delta^2}$。后一种情形用 $g=0$ 即可。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** 每个增益 $1/j$ 均非零，故 $A$ 单射。但 $A^*g=\ell$ 会迫使每个 $g_j=1$，不是 $\ell^2$ 中的向量。用前 $N$ 项均为一、其余为零的 $g$，残差范数 $\le N^{-1/2}$（比较 $\int_N^\infty t^{-2}dt$），而 $\|g\|=\sqrt N$。取 $N=\lceil1/\delta\rceil$，得 $e_\delta=O(\sqrt\delta)$。同一个 $N$ 下，取 $x$ 在 $N,\ldots,2N$ 的 $N+1$ 项均为 $1/\sqrt{N+1}$。它范数为一、$\|Ax\|\le1/N\le\delta$，目标至少为 $\sqrt{N+1}/(2N)\ge1/(2\sqrt N)$，故有同阶下界。对 $0<\delta\le1$，$N\le 2/\delta$，确可用统一正常数写成 $\sqrt\delta$ 下界。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 兼容零读数需 $|x_1|\le\min(2,\delta/2)$，而 $x_2$ 取零便可以达到允许的最大 $|x_1|$。所以 $e_\delta=\min(6,3\delta/2)$。所有无残差表示里 $g_1=3/2$、$g_2$ 任意，增益是 $\sqrt{9/4+g_2^2}$；最小者取 $g_2=0$，给 $3/2$。第二个仪器坐标没有信号，读它不能减小任何目标残差，只会放大最坏噪声。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** 恒零的最坏误差为 $R\|\ell\|$。若 $z_*=R\ell/\|\ell\|$ 满足 $\|Az_*\|\le\delta$，则由 $e_\delta\ge L(z_*)=R\|\ell\|$ 知恒零最优；这个条件正是题给不等式。反过来，若恒零最优，则 $e_\delta=R\|\ell\|$。从定义选一列兼容零数据的 $z_n$，必要时改符号，使 $L(z_n)\to R\|\ell\|$。由 $\|z_n\|\le R$，
$$
\|z_n-z_*\|^2\le 2R^2-\frac{2R}{\|\ell\|}\langle\ell,z_n\rangle\longrightarrow0 .
$$
连续性给 $\|Az_*\|\le\delta$。所以数据是否已经对这个目标无用，要看沿 $\ell$ 方向的观测大小，而不一定要比较整个算子的最大增益。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1。** 对第一坐标，非零权重是 $(1/10)/(1/100+1/25)=2$，故 $g_*=(2,0)^{\mathsf T}$，风险为 $(1/25)/(1/100+1/25)=4/5$。对第二坐标，$g_*=(0,50/101)^{\mathsf T}$，因为 $2/(4+1/25)=50/101$；风险为 $(1/25)/(4+1/25)=1/101$。相同噪声方差下，极小增益的方向读不清，精确最坏风险仍接近该目标不看数据时的一。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2。** 取参数 $\pm b$。两数据律完全相同，记该律下的估计为同一个随机变量 $Z$；两目标分别是 $\pm1$。则
$$
\frac12\mathbb E[(Z-1)^2+(Z+1)^2]=1+\mathbb E Z^2\ge1.
$$
因此最大风险至少一。恒零规则在全参数球上的最大平方误差为 $\sup_{\|\theta\|\le1}(b^{\mathsf T}\theta)^2=1$，所以这个下界取到。这里不必接受定理 17.3 的较粗常数。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3。** $C=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，$C^{-1}b=(2/3,-1/3)^{\mathsf T}$，故 $R_{\rm lin}=2/3$、$v=(2/3,-1/3)^{\mathsf T}/\sqrt{2/3}$。计算得 $\|v\|^2=5/6$，$|Bv|^2=1/6$。从而可以直接给 $R_*\ge(2/3)\Phi(-1/\sqrt6)$，比 $(2/3)\Phi(-1)$ 强。原因是本例中构造出的参数对，在观测空间里实际上比一个噪声标准差还近。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4。** 线性估计 $gY$ 的最坏风险为 $R^2(1-g)^2+\sigma^2g^2$。求导取零得 $g=R^2/(R^2+\sigma^2)$，代回为 $R^2\sigma^2/(R^2+\sigma^2)$。若 $\sigma\downarrow0$，$g\to1$，风险渐近于 $\sigma^2$，直接读数据几乎足够；若 $\sigma\to\infty$，$g\to0$，风险趋于 $R^2$，接近不看数据的恒零规则。这个计算只在线性类中求精确最优。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5。** 方差项变为 $\sigma^2g^{\mathsf T}\Sigma g$，一阶条件直接给 $g_*=(BB^{\mathsf T}+\sigma^2\Sigma)^{-1}Bb$。等价地，先对观测乘可逆矩阵 $\Sigma^{-1/2}$，得到噪声协方差 $\sigma^2I_m$、新设计矩阵 $\Sigma^{-1/2}B$。所以风险为
$$
b^{\mathsf T}(I_n+\sigma^{-2}B^{\mathsf T}\Sigma^{-1}B)^{-1}b.
$$
可逆变换不损失数据，每种原规则与一个变换后规则对应，故定理 17.3 的常数也原样适用。在题给数值中，$\Sigma^{-1}B=(1/3,1/3)^{\mathsf T}$，所以风险为 $(1+2/3)^{-1}=3/5$，原坐标的权重为 $(1/5,1/5)^{\mathsf T}$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1。** 因 $|sn_\theta+ut_\theta|^2=s^2+u^2$，投影是 $\sqrt{2\pi}\,e^{-s^2/2}$，和方向无关。一维变换为 $2\pi e^{-\sigma^2/2}$，所以 $(\Lambda p)(\theta,0)=\int_{\mathbb R}|\sigma|e^{-\sigma^2/2}\,d\sigma=2$。式（18.2）给 $f(0)=\pi\cdot2/(2\pi)=1$，与原式一致。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2。** 分解 $a=(a\cdot n_\theta)n_\theta+(a\cdot t_\theta)t_\theta$。投影中把 $u$ 改为 $u-a\cdot t_\theta$，得到 $Rf_a(\theta,s)=Rf(\theta,s-a\cdot n_\theta)$。对 $s$ 变换得到因子 $e^{-i\sigma a\cdot n_\theta}$；二维平移因子 $e^{-ia\cdot\xi}$ 在 $\xi=\sigma n_\theta$ 上正好就是它。这里平移在积分线切向上的分量只重新标记了积分变量。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3。** 当 $|s|\le R$，满足 $s^2+u^2\le R^2$ 的 $u$ 区间长度是 $2\sqrt{R^2-s^2}$；否则长度零。投影对 $s$ 的积分为
$$
\int_{-R}^R 2\sqrt{R^2-s^2}\,ds
=2R^2\int_{-\pi/2}^{\pi/2}\cos^2 t\,dt=\pi R^2 .
$$
这是坐标变换后对示性函数的双重积分；该函数可积即可，无须光滑，更无须满足 Schwartz 条件。不能仅据此套用正文针对光滑图像的逐点反演式。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4。** 二维 Plancherel 在频域给 $(2\pi)^{-2}\int|\xi|^{2\beta}|\widehat f(\xi)|^2d\xi$。换为 $(\theta,\sigma)$ 后，幂次因面积元加一，得到 $|\sigma|^{2\beta+1}|\widehat p(\theta,\sigma)|^2$。最后一维 Plancherel 给
$$
\||D|^\beta f\|_2^2
=\frac1{2\pi}\int_0^\pi \|\Lambda^{\beta+1/2}p(\theta,\cdot)\|_2^2\,d\theta .
$$
需要读出的是 $\beta+1/2$ 阶的一维投影滤波范数。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5。** 令两项上界 $A T^{-\alpha}$ 与 $\delta T^{1/2}/\sqrt{2\pi}$ 相等，得 $T=(\sqrt{2\pi}A/\delta)^{2/(2\alpha+1)}$。把它代入两项的和得到误差界
$$
2A^{1/(2\alpha+1)}
\left(\frac{\delta}{\sqrt{2\pi}}\right)^{2\alpha/(2\alpha+1)} .
$$
这里的配平是便于明确得出幂次的选择，并没有声称取到最坏误差的最优常数。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1。** 取 $f(x_1,x_2)=a(x_1)b'(x_2)$。非零紧支撑的 $b$ 不会是常数，故 $b'\not\equiv0$，$f$ 非零。沿法向 $(1,0)$ 的投影是 $a(s)\int_{\mathbb R} b'(u)\,du=0$。这说明纵向变化可以全部抵消，即使函数并非处处为零。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2。** 取 $f(x_1,x_2)=a'(x_1)b'(x_2)$。沿任一坐标轴方向积分都含一个全直线导数，数据为零。但沿 $n=(1,1)/\sqrt2$ 的投影，其一维傅里叶变换为
$$
-\tfrac{\sigma^2}{2}\widehat a(\sigma/\sqrt2)\widehat b(\sigma/\sqrt2).
$$
因为 $\widehat a(0)=\int a>0$、$\widehat b(0)=\int b>0$，连续性保证当 $\sigma$ 非零但足够小时，两个因子仍非零。此方向的投影不可能恒零。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3。** 在其中一球内取非零实非负光滑紧支撑函数 $\rho$，设 $\widehat f(\xi)=\rho(\xi)+\rho(-\xi)$。这是非零实偶函数，所以逆变换 $f$ 实值且为 Schwartz 函数。各观测径向线与频率支撑不交，切片公式使其每个观测投影的一维傅里叶变换都为零。所得 $f$ 不可能紧支撑；若紧支撑，则可对 $\widehat f$ 沿复直线使用命题 19.1 的同一解析论证，从它在频域支撑之外的开集为零推出到处为零。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4。** $v\cdot t_\theta=\cos\theta\ge\cos\alpha>0$，可取 $c=\cos\alpha$。设 $M_N=\max_{j=0,\ldots,N}\|\partial_1^j\partial_2^{N-j}\phi\|_\infty$。将方向导数按二项式展开，得到绝对值上界 $(|\sin\theta|+|\cos\theta|)^N M_N\le 2^{N/2}M_N$。任何积分线在支撑球内长至多 $2R$，这样
$$
|Rf_k(\theta,s)|\le 2R\,2^{N/2}M_N(k\cos\alpha)^{-N},
$$
同时 $|s|>R$ 时值为零。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5。** 取 $f_k^\pm=\phi(1\pm\cos(kv\cdot x))$，两者都非负且支撑在同一球内。以 $R\phi$ 为共同的带噪数据；所需数据误差分别是 $-Rf_k$ 和 $+Rf_k$，两者范数均可因增大 $k$ 而小于 $\delta$。但 $\|f_k^+-f_k^-\|_2=2\|f_k\|_2\to\sqrt2\|\phi\|_2>0$。例如可对每个 $\delta$ 都挑到使二者差大于 $\|\phi\|_2$ 的 $k$。由三角不等式，任何仅根据共同数据给出的单一重建，对至少一幅图像有大于 $\|\phi\|_2/2$ 的误差。

</div>

## 第二十章　圆盘上的脊多项式与 Chebyshev 投影

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

写 $x_1=s\cos\theta-u\sin\theta$。沿对称弦积掉 $u$ 项，得 $2sb(s)\cos\theta$。$x_1$ 关于第一坐标反射变号，故对常数正交；用 $U_1(s)=2s$、$x_1(n_\theta)=\cos\theta$ 也得到同式。对第二个多项式，
$$
x_1^2-x_2^2=(s^2-u^2)\cos(2\theta)-2su\sin(2\theta),
$$
所以积分为 $\tfrac23 b(s)(4s^2-1)\cos(2\theta)$。它与常数正交，因为换 $x_1,x_2$ 使之变号；与每个线性项正交，因为整体反射 $x\mapsto-x$ 保持它而让线性项变号。边界值为 $\cos(2\theta)$，$U_2(s)=4s^2-1$，和（20.2）相符。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

三个候选是
$$
Z_{2,0}=2(x_1^2+x_2^2)-1,\qquad
Z_{2,\pm2}=(x_1\pm i x_2)^2.
$$
全都与一次项正交（整体反射）；后两个与常数正交（角频率非零），第一个常数积分为 $\pi\int_0^1(2t-1)dt=0$，其中 $t=|x|^2$。因而都在 $V_2$，又分别有边界值 $1,e^{2i\theta},e^{-2i\theta}$，由推论 20.3 的唯一性即知它们等于所求。第一个平方范数是 $\pi\int_0^1(2t-1)^2dt=\pi/3$；后两个模平方均为 $|x|^4$，积分为 $\pi\int_0^1t^2dt=\pi/3$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

有 $p=\tfrac12 Z_{2,0}-\tfrac12 Z_{0,0}$，其中 $Z_{0,0}=1$。用（20.2）分别投影，
$$
Rp(\theta,s)=\tfrac13 b(s)(4s^2-1)-b(s)=-\tfrac43 b(s)^3.
$$
当 $|s|<1$ 时此值非零。两个次数层的边界读数虽互相抵消，但它们各自的偏移轮廓不同，不能在投影中相消。公式（20.2）只适用于一个次数层，不能按普通总次数直接套在这个混合多项式上。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

公式（20.4）给
$$
p=\frac14\bigl(2Q_{3,0}-Q_{3,\pi/2}+3Q_{3,3\pi/4}\bigr).
$$
这三支脊是 $\alpha_j=\pi j/4$ 给出的正交基子集，每支平方范数为 $\pi$。故所求平方范数为 $\pi(2^2+(-1)^2+3^2)/16=7\pi/8$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

令 $t=|x|^2$。与任意三次以下单项式求内积，可以先把该单项式沿圆周方向平均。度数为奇数的平均为零；偶数部分的平均只可能是常数或常数倍的 $t$。而
$$
\int_0^1(6t^2-6t+1)dt=0,\qquad
\int_0^1t(6t^2-6t+1)dt=0.
$$
所以候选在 $V_4$ 中，且圆周值为一，因此是 $Z_{4,0}$。再用（20.2）与递推得
$$
RZ_{4,0}(\theta,s)=\tfrac25 b(s)(16s^4-12s^2+1),
$$
只依赖 $s$，与径向对称性相符。

</div>

## 第二十一章　圆盘 Radon 的奇异值与最优次数截断

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

$g_{3,1}$ 满足频率奇偶且 $|1|\le3$，属于可见空间。$g_{2,4}$ 虽奇偶正确却 $|4|>2$，与整个值域闭包正交。因此 $y$ 不在闭包内，到闭包的距离是 $\|2g_{2,4}\|_Y=2$。由 $\sigma_3=\sqrt{\pi/2}$，唯一拟合其可见部分的输入为 $\sqrt{2/\pi}\,f_{3,1}$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

第 $d$ 层有 $d+1$ 个方向，故截断保留 $(N+1)(N+2)/2$ 维。按重数排列时，$s_j=\sigma_d$ 对应的索引段为
$$
\frac{d(d+1)}2<j\le\frac{(d+1)(d+2)}2.
$$
因此 $d+1$ 与 $\sqrt j$ 同阶，而 $\sigma_d$ 与 $(d+1)^{-1/2}$ 同阶，所以 $s_j\asymp j^{-1/4}$。按度数报告和按单个奇异值索引报告，指数不同正是因为重数增长。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

这些 $g_{d,d}$ 都是允许方向，且相互正交归一；$Y$ 中收敛等价于 $\sum_d(d+1)^{-2\gamma}<\infty$，即 $\gamma>1/2$。要进值域，按（21.3）还要除以 $\sigma_d$，于是输入平方系数之和为 $(2\pi)^{-1}\sum_d(d+1)^{1-2\gamma}$。这恰在 $\gamma>1$ 时有限。端点 $\gamma=1/2$ 在输出空间已发散；$\gamma=1$ 时数据在值域闭包，但其逆系数仍发散。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

$\sigma_1=\sqrt\pi$，所以截断噪声的最坏范数为 $1/4$，先验尾部的最坏范数为 $1/3$，二者正交。由（21.4）最坏范数为 $\sqrt{1/16+1/9}=5/12$。取 $f=\tfrac13 f_{2,0}$ 与 $e=(\sqrt\pi/4)g_{1,1}$；前者恰用完先验预算且被截去，后者恰用完噪声预算并被反演成 $\tfrac14f_{1,1}$。误差的两项正交，因此这个上界被达到。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

取与角度无关的 $e(s)=(1-s^2)^{-1/4}$。无权范数平方为 $\pi\int_{-1}^1(1-s^2)^{-1/2}ds=\pi^2$。但加权范数平方需积分 $\pi(1-s^2)^{-1}$，端点处发散。将它截为 $e_\varepsilon=e\,\mathbf1_{\{|s|\le1-\varepsilon\}}$，无权范数始终不超过 $\pi$，而加权范数平方等于
$$
\pi\int_{-1+\varepsilon}^{1-\varepsilon}\frac{ds}{1-s^2}
=\pi\log\frac{2-\varepsilon}{\varepsilon}\ \longrightarrow\ \infty.
$$
这些噪声都在偏移上为偶，故范数换算失效与半圈的方向选择无关。

</div>

## 第二十二章　稀疏凸正则化、软阈值与可核查对偶证书

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

第一坐标阈值 $\alpha/\sigma=1/2$，故 $x_1=(3-1/2)/2=5/4$；第二坐标数据绝对值小于阈值一，第三坐标数据绝对值小于阈值二，二者均为零；第四坐标系数为零，最优也是零。故

$$
x^\star=(5/4,0,0,0),\qquad r=(1/2,-1/2,1,10).
$$

计算 $A^\mathsf Tr=(1,-1/2,1/2,0)$，第一坐标等于 $\alpha$ 乘正号，后三坐标的绝对值均不超过一，满足最优判据。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$A^\mathsf Ty=(2,3)^\mathsf T$，其无穷范数为三。零向量最优的充要条件是 $\alpha\ge3$。由于任意两个最优点必须有相同的预测 $Ax$（平方损失严格凸于预测），所以最优预测只能为零。这里 $A$ 还具有非零行列式 $-1$，本身单射，所以最优向量也是唯一的零向量。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

令 $s=x_1+x_2$，则 $\|x\|_1\ge|s|$，且每个 $s$ 都可选取例如 $(s,0)$ 达到等号。原问题可先最小化

$$
\tfrac12(s-3)^2+|s|.
$$

软阈值给出唯一最优 $s=2$，相应值为 $1/2+2=5/2$。若 $s=2>0$，绝对值三角不等式取等当且仅当 $x_1,x_2$ 均非负。因此述及的非负线段恰好是全部最优解。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

对该点，残差 $r=y-Ax^\star=(1,-1/2)^\mathsf T$，并且

$$
A^\mathsf Tr=(1,-1/2,1/2)^\mathsf T.
$$

第一坐标非零且符号正；第二、三坐标均为零且对应绝对相关为 $1/2<1$。所以这是最小解；其支撑仅为第一列，该列非零故单射，严格支撑证书还保证唯一。取对偶点 $u=r$，原值为

$$
F(x^\star)=\frac12(1+1/4)+2=\frac{21}8.
$$

对偶值为

$$
D(u)=3+\frac14-\frac12(1+1/4)=\frac{21}8,
$$

故间隙为零。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

候选的残差 $y-A\widetilde x=(2,-1/2)^\mathsf T$，故原目标值 $F(\widetilde x)=\tfrac12(4+1/4)+1=25/8$。第四题对偶证书值仍为 $21/8$，间隙为 $4/8=1/2$。

也可直接用间隙恒等式：平方项 $\tfrac12\|(2,-1/2)-(1,-1/2)\|^2=1/2$，而 $\|\widetilde x\|_1-\widetilde x^\mathsf TA^\mathsf Tu=1-1=0$。对偶值不超过最优值，所以原候选离最优的目标值差不超过 $1/2$；这里第四题证书已达到最优，故该差实际上恰为 $1/2$。

</div>

## 第二十三章　凸 Bregman 误差、源条件与稀疏支撑的定量稳定

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

直接展开内积，

$$
\begin{aligned}
D_{x^\dagger}^J(x,x^\dagger)
&=\tfrac12\|x\|^2-\tfrac12\|x^\dagger\|^2-\langle x^\dagger,x-x^\dagger\rangle\\
&=\tfrac12\|x-x^\dagger\|^2.
\end{aligned}
$$

若还满足源条件 $x^\dagger=A^*w$，取 $\alpha=c\delta$，定理23.1 给出

$$
\|x_\alpha^\delta-x^\dagger\|
\le\sqrt{2\delta(1/(2c)+W+cW^2/2)}.
$$

因此所得普通范数上界为 $O(\sqrt\delta)$；它并不单凭这一界保证 $O(\delta)$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

Bregman 界由三项相加，

$$
\frac{\delta^2}{2\alpha}+W\delta+\frac{\alpha W^2}{2}
=\frac1{400}+\frac3{100}+\frac9{100}=\frac{49}{400}.
$$

残差界为 $\delta+2\alpha W=1/100+6/50=13/100$。即 Bregman 误差不超过 $0.1225$、残差不超过 $0.13$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

取 $w=1$，则 $p=A^\mathsf Tw=(1,0)\in\partial\|x^\dagger\|_1$。支撑为第一坐标，支撑外 $p_2=0$，可取 $\gamma=0$。$A_S$ 非零标量一，故单射。由软阈值，

$$
x_\alpha^\delta=(1+\varepsilon-\delta,\,0),
$$

因为 $1+\varepsilon-\delta\ge1-2\delta>0$。普通误差 $\|x_\alpha^\delta-x^\dagger\|_2=|\varepsilon-\delta|\le2\delta$，而 Bregman 误差恰为 $|1+\varepsilon-\delta|-(1+\varepsilon-\delta)=0$。这显示 Bregman 误差为零不意味着普通向量没有误差。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

取 $w=1$，得 $A^\mathsf Tw=(1,1)\in\partial\|x^\dagger\|_1$。支撑是全部两个坐标，$A_S$ 的核含 $(1,-1)$，故不单射。

令 $s=x_1+x_2$，和前章相同，先最小化 $\tfrac12(s-2)^2+\alpha|s|$ 得 $s=2-\alpha>0$。取 $x_\alpha=(2-\alpha,0)$，其分量非负且和为这个最优 $s$，绝对值三角不等式取等，故它是原问题最小者。Bregman 误差为

$$
\|x_\alpha\|_1-\|x^\dagger\|_1-(1,1)\cdot(x_\alpha-x^\dagger)
=(2-\alpha)-2+\alpha=0.
$$

普通误差为 $\sqrt{(1-\alpha)^2+1}$，趋于 $\sqrt2$ 而非零。这表明若缺少支撑上的单射性，源条件与 Bregman 收敛并不足以控制普通范数误差。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

令 $\alpha=\delta$，$W=2$，则 $B_\alpha=\delta/2+2\delta+2\delta=(9/2)\delta$。定理中的残差组合项为 $(2\delta+2\delta W)/\sigma_S=6\delta$；支撑外组合项为 $(1+\kappa/\sigma_S) B_\alpha/(1-\gamma)=2(9\delta/2)/(1/2)=18\delta$。所以普通误差至多 $24\delta$。若要求误差严格小于 $1/10$，充分条件是 $\delta<1/240$（并且 $\delta>0$）；这样任一真解非零坐标的绝对变化小于其绝对值，故不能改变符号。

</div>

## 第二十四章

[回到本章习题](24_one_dimensional_tv_denoising_and_prefix_certificates.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 若 $0\le\lambda<(y_2-y_1)/2$，取 $u=(y_1+\lambda,y_2-\lambda)$。其唯一内部前缀残差为 $\lambda$，总残差为零，对应正跳变。若 $\lambda\ge(y_2-y_1)/2$，取两点都等于 $(y_1+y_2)/2$，前缀残差为 $(y_2-y_1)/2$，仍在约束内且不用匹配非零跳变的符号。故阈值为 $(y_2-y_1)/2$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 均值为 $3/2$，常数候选的三个内部前缀残差依次为 $-3/2,0,3/2$，故阈值为 $3/2$。证书允许等号：贴壁不强制出现跳变，只是若发生跳变就必须贴对一侧。$\lambda=3/2$ 时常数候选已经满足全部最优条件。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** $m=2,l=3$，故阈值为 $(2\cdot3/5)\cdot6=36/5$。在 $\lambda=2$ 时，
$$
 u=(1,1,16/3,16/3,16/3).
$$
总和为 $2+16=18$，等于原数据总和。前缀残差由零升到第二点的二，又按每点 $2/3$ 下降到零，且唯一正跳变在峰值前缀处。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 若 $0\le\lambda<A/3$，取 $u=(\lambda,A-2\lambda,\lambda)$。其中间值比两端高，两个前缀依次为 $\lambda,-\lambda$，恰对应正、负跳变，总残差为零。若 $\lambda\ge A/3$，常数 $u_i=A/3$ 的前缀为 $A/3,-A/3$，均在管内，所以它是唯一解。两表达式在阈值处连续接合。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 由 $u_i-y_i=z_i-z_{i-1}$，对内部点使用两个绝对值界 $|z_i|,|z_{i-1}|\le\lambda$，得至多 $2\lambda$。端点有一侧前缀为零，故至多 $\lambda$。上一题在 $0<\lambda<A/3$ 时有 $u_2-y_2=-2\lambda$，给出内点等号。

</div>

## 第二十五章

[回到本章习题](25_taut_string_geometry_and_tv_comparison_principle.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 逐个使用严格内点的导数条件，得到 $u_k=u_{k+1}$ 对 $r\le k\le s$ 成立。故从第 $r-1$ 个点到第 $s+1$ 个点的 $s-r+2$ 个相邻小段斜率相同，每段斜率为 $(U_{s+1}-U_{r-1})/(s-r+2)$，所以这些点共线。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 将 $y$ 看成 $(0,3,0)$ 加一，原题的去噪解为 $(3/2,3,3/2)$。所以 $U=(0,3/2,9/2,6)$，而 $Y=(0,1,5,6)$。在第一个内部点，$U_1=Y_1+1/2$，斜率从 $3/2$ 升为三；在第二个内部点，$U_2=Y_2-1/2$，斜率从三降为 $3/2$，与证书的方向相符。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** $e^x$ 光滑严格凸，所以定理 25.1 使最优折线不变。也可直接算：第一个内部顶点的偏导 $e^{3/2}-e^3<0$，它在上壁，唯一可行单点方向朝下；第二个偏导 $e^3-e^{3/2}>0$，它在下壁，只能朝上。任一可行位移的总代价一阶变化都非负，凸性再保证整体最优。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 设 $m=\min_i y_i$、$M=\max_i y_i$。常数序列去噪后仍保持常数，比较原理将解夹在 $m\mathbf 1$ 与 $M\mathbf 1$ 之间。对标定误差，(25.4) 给每个输出坐标改变量至多 $\delta$。当所有输入坐标统一增加 $\delta$，平移恒等式说明每个输出也精确增加 $\delta$，这个界可达到。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** $\lambda=0$ 时输出是 $(1,4,1)$；$\lambda=1/2$ 时输出是 $(3/2,3,3/2)$，两端上升，中间下降。其实任何两个罚强度的解都与原数据有相同总和。如果它们不相同，就不能处处沿同一个方向变化，因为那样总和会严格变化。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 给定 $h\in\ker A$，有 $Bh=0$、$\langle g,h\rangle=\langle y,Ah\rangle=0$。对 $j\ge1$，$\langle B^jg,h\rangle=\langle g,B^j h\rangle=0$，因为 $B$ 对称。所以 $\mathcal K_m\subset(\ker A)^\perp$。对搜索空间任意非零向量 $v$，$Av\ne0$，故残差平方的二次项 $\|Av\|^2$ 正定。有限维下它严格凸且强制性，给唯一极小点。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 一阶条件取 $q=1$：
$$
 0=\int (1-\alpha t)t\,d\mu_y,\qquad
 \alpha=\frac{\int t\,d\mu_y}{\int t^2\,d\mu_y}.
$$
根 $\theta=\alpha^{-1}=\int t^2d\mu_y/\int td\mu_y$，是以 $t\,d\mu_y$ 为权的正谱平均，落在最小与最大谱点之间；当有至少两个谱点且权重都正，严格位于二者之内。单谱点的情况根就等于该谱点，一步结束。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 第二步取 $p_2(t)=(1-t/t_1)(1-t/t_2)$，在两个谱点均为零，故最优。第一步只有一个根 $\theta\in(t_1,t_2)$，因 $p_1(t)=1-t/\theta$，恰有 $p_1(t_1)>0$、$p_1(t_2)<0$。在两个本征方向的输入同号时，相乘后第一项维持符号，第二项反号；总残差范数虽然最小，各谱坐标不必同号或同步下降。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** $A^\top(y+d_0)=A^\top y$，所以整个搜索空间不变。对任意候选 $x$，$Ax$ 在 $\operatorname{Ran}A$ 内，故增加 $d_0$ 只改变残差的不可拟合项，从 $y_0$ 变为 $y_0+d_0$；正谱部分完全相同。两个目标函数在搜索空间上只差常数 $\|y_0+d_0\|^2-\|y_0\|^2$，所以每一步的唯一极小解相同。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 记正谱点为 $t_1,t_2$。矩阵多项式在同一本征值的整个本征空间只乘一个系数，$\|E_{t_j}y\|^2$ 是该空间内数据的总平方权重。取 $p_2(t)=(1-t/t_1)(1-t/t_2)$ 已同时消掉这两个本征空间中的全部数据，与它们的维数无关。残差只剩不在量程内的部分，不能再减小。因为两个谱点上都有数据，一次多项式无法同时令两处为零，所以在非退化情况下恰是两步。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 若 $p_2(t)=(1-t/\theta_1)(1-t/\theta_2)$，则 $1-p_2(t)=t(\theta_1^{-1}+\theta_2^{-1})-t^2/(\theta_1\theta_2)$，所以 $q_1(0)=\theta_1^{-1}+\theta_2^{-1}$。一根趋零而另一根固定时，这个数无界，且 (27.2) 控制的谱区间也随最小根缩小。于是不能只看“迭代步数为二”就断言弱方向仍有统一保护。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 用 $T_1(x)=x$，候选是 $p(t)=1-2t/(a+b)$；在两端的值分别为 $\pm(b-a)/(a+b)$，故区间上的最大绝对值就是 $(b-a)/(a+b)$。CGLS 则按当前数据权重最小化平方残差，其单根是 $\int t^2d\mu_y/\int td\mu_y$。只有这个根恰为区间中点等情形时，实际 $p_1$ 才与候选相同。用候选证明的是对最小残差的上界，不是等价算法。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 第一步预测值 $Ax_1=(\alpha,\alpha\eta^2\delta)$。以分母 $D=1+\eta^4\delta^2$ 写残差的两项为
$$
 -\frac{\eta^2\delta^2(1-\eta^2)}{D},
 \qquad \frac{\delta(1-\eta^2)}{D}.
$$
平方和即 $\delta^2(1-\eta^2)^2/D$。所给数值下，从零步的残差 $\sqrt{1+\delta^2}>1$ 出发；一步残差约 $0.0198$，低于 $\tau\delta=0.04$，所以在一步停止。若硬做第二步，重建的弱方向成为 $\delta/\eta=0.2$，第一方向恰好为一，真解误差等于 $0.2$，虽残差为零。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 单坐标数据 $e_1,e_2$ 各只含一个正谱点，第一步已经精确拟合，解分别为 $(1,0)$ 和 $(0,1/\eta)$。数据 $e_1+e_2$ 则给
$$
 x_1=(\alpha,\alpha\eta),\qquad
 \alpha=\frac{1+\eta^2}{1+\eta^4}>1 .
$$
它的第一个坐标已不是两个单独输出之和的一，因此不可加。数据相位方向不变而幅度乘非零实常数时，谱权重同乘该常数的平方，迭代可以齐次，但齐次并不足以给线性。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** $A x^\dagger$ 在量程内，因此 $y_0$ 就是 $e$ 到 $\ker A^\top$ 的正交投影。投影不增加范数，故 $\|y_0\|\le\delta$。有限维精确算术中，至多在所有可见正谱点的个数那么多步后，残差就是 $y_0$（没有可见正谱点时在零步已是它）。对 $\tau\ge1$，此时停止不等式必成立，故存在第一步合格的最小编号。若 $\tau<1$，例如 $A=\operatorname{diag}(1,0)$、$x^\dagger=(1,0)$、$e=(0,\delta)$，不可见的残差范数始终为 $\delta$，即使正谱部分拟合完也不能达到 $\tau\delta$。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1　解。** 取 $u_0^{(n)}=\varphi_n$。则 $\|u_0^{(n)}\|_2=1$，而 $\|A_Tu_0^{(n)}\|_2=e^{-Tn^2}\to0$。因为 $A_T$ 的每个系数乘子都正且不为零，零终温的唯一原像是零，但趋于零的这列终温的原像不趋于零，所以逆算子在其值域上也不连续。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2　解。** 若 $h=c\varphi_n$，初温预算给 $|c|\le R n^{-s}$，数据限制给 $|c|\le\delta e^{Tn^2}$。最大可取幅度为二者的最小值。选择达到该幅度的 $h$，对 $h,-h$ 分别用 $-A_T h,+A_T h$ 作噪声，均得到零数据。因此最坏误差至少为 $\min(Rn^{-s},\delta e^{Tn^2})$；任意取 $n$ 都成立，所以也可对 $n$ 取上确界。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3　解。** 取 $u_0=R(N+1)^{-s}\varphi_{N+1}$ 用满初温预算，取 $\eta=\delta\varphi_N$ 用满噪声预算。截断完全漏掉初温的唯一模态，却把噪声模态恢复成 $\delta e^{TN^2}\varphi_N$。两个误差在不同正交模态上，故平方误差恰为 $\delta^2e^{2TN^2}+R^2/(N+1)^{2s}$。可见 (28.3) 对这个固定截断规则是最坏误差的精确表达式。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4　解。** 数据噪声预算取 $\delta_n$ 时，$L=Tn^2$，朴素截断恰取 $N=n$。选择真初温零和噪声 $\eta=\delta_n\varphi_n$，截断输出是 $e^{Tn^2}\delta_n\varphi_n=R\varphi_n$，误差为 $R$。所以不能把“噪声刚能盖住的频率”直接当成可稳定反演的最后一项；要让该项的反演放大乘噪声预算仍趋零，譬如使用 $L-\alpha\log L$ 距离。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5　解。** 由于 $TN^2\le\gamma L$，(28.3) 第一项不超过 $R^2e^{-2(1-\gamma)L}$，比 $R^2(T/L)^s$ 小一个趋零的因子。$N+1\sim\sqrt{\gamma L/T}$，所以第二项除以 $R^2(T/L)^s$ 趋于 $\gamma^{-s}$。按 28.3 这就是固定规则的精确最坏平方误差，开平方后得到所给常数。最后由 (28.2)，所有规则的最坏误差都至少是 $R(T/L)^{s/2}(1+o(1))$。对任意 $p>0$，这个尺度与 $\delta^p=R^p e^{-pL}$ 之比趋无穷，故不存在统一的普通幂律上界。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1　解。** 对同一数据相容的两份初温 $u_1,u_2$，设 $h=u_1-u_2$。则 $\|h\|_2\le 2R$，并且 $A_T h$ 等于两个噪声的差，范数至多 $\delta_1+\delta_2$。由 (29.1)，
$$
 \|A_\tau h\|_2\le(2R)^{1-\theta}(\delta_1+\delta_2)^\theta .
$$
若 $\delta_1=\delta_2=\delta$，右边为 $2R^{1-\theta}\delta^\theta$。这是两个候选的直径上界，不是必须把单份恢复误差也乘二。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2　解。** 两份初温取 $\pm R\varphi_n$，各自用噪声 $\mp R e^{-Tn^2}\varphi_n$ 抵消，正好满足给定预算并产生零数据。两份目标温度为 $\pm R e^{-\tau n^2}\varphi_n$，三角不等式迫使任何同一估计至少对一个有误差 $R e^{-\tau n^2}=R^{1-\theta}\delta^\theta$。沿 $n\to\infty$，若尝试 $\delta^p$、$p>\theta$，此下界与其比值为 $R^{1-\theta}\delta^{\theta-p}\to\infty$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3　解。** 写 $A=a_n,B=a_{n+1}$，则
$$
 \nu=\frac{A^\theta-B^\theta}{A-B}>0,\qquad
 \mu=\frac{A B^\theta-B A^\theta}{A-B}>0.
$$
第二个分子为 $AB[B^{\theta-1}-A^{\theta-1}]$，严格为正。函数 $x^\theta$ 的导数递减，区间右边的割线斜率不超过区间内的 $\nu$，因此向右延伸的直线在函数上方；左边的割线斜率不小于 $\nu$，从 $B$ 向左延伸直线也在函数上方。两节点之间没有其他采样点，所以所有节点都被控制。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4　解。** 记 $q=q_n$。由 $\omega a_n+(1-\omega)a_{n+1}=\sqrt{a_na_{n+1}}$ 得
$\omega=(\sqrt q-q)/(1-q)=\sqrt q/(1+\sqrt q)$。于是
$$
 \frac{L(x_*)}{x_*^\theta}
     = \frac{q^{(1-\theta)/2}+q^{\theta/2}}{1+\sqrt q}.
$$
两个指数都严格正，故 $q\to0$ 时该比值趋零。误差本身与包络的比值还要对它开平方，也仍趋零。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5　解。** 由于 $A_\tau$ 在第一模态的乘子最大，零估计的最坏误差是 $\sup_{\|u_0\|_2\le R}\|A_\tau u_0\|_2=R e^{-\tau}$。另一方面，$\pm R\varphi_1$ 的终温范数均为 $R e^{-T}\le\delta$，可以用相反噪声送到同一个零数据。其目标间距为 $2R e^{-\tau}$，故任何算法至少有一个误差不小于 $R e^{-\tau}$，所给零估计正好达到下界。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

取 $L=R^2$，在变换坐标内 $F(v)=L-(L-v)=v$。故
$$
 g(x)=\int_0^x \frac v{\sqrt{x-v}}\,dv
 =x^{3/2}B(2,1/2)=\frac43 x^{3/2},
$$
即 $p(s)=\frac43(R^2-s^2)^{3/2}$。再做一次 Abel 积分：
$$
 \mathcal Ag(x)=\frac43 x^2 B(5/2,1/2)=\frac{\pi}{2}x^2.
$$
因为 $B(5/2,1/2)=3\pi/8$。按照 (30.5)，导数除以 $\pi$ 恰为 $F(x)=x$，将 $x$ 换回 $R^2-r^2$ 即得到原密度。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

由 $v=xt$ 换元，
$$
 \mathcal A(v^\gamma)(x)=x^{\gamma+1/2}B(\gamma+1,1/2)
 =\frac{\sqrt\pi  \Gamma(\gamma+1)}{\Gamma(\gamma+3/2)}
 x^{\gamma+1/2}.
$$
再做一次 Abel 积分得到乘积
$$
 B(\gamma+1,1/2) B(\gamma+3/2,1/2)x^{\gamma+1}
 =\frac{\pi}{\gamma+1}x^{\gamma+1}.
$$
它等于 $\pi\int_0^x v^\gamma dv$，核对了复合公式。有限区间上 $F\in L^1$ 恰为 $\gamma>-1$，在此范围内 $F$ 有界当且仅当 $\gamma\ge0$。当 $-1<\gamma<0$ 时仍然允许函数在零端发散，只要按题目要求以可积和几乎处处意义处理。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

由 $|\mathcal AF(x)|\le\|F\|_\infty\int_0^x (x-v)^{-1/2}dv=2\|F\|_\infty\sqrt x$，且 (30.6) 给出全区间半阶 Hölder 连续性，故 $\mathcal AF$ 在零端的连续值为零。若 $g(x)=a+b\sqrt x$，则
$$
 \mathcal Ag(x)=2a\sqrt x+\frac{\pi b}{2}x,\qquad
 F(x)=\frac{a}{\pi\sqrt x}+\frac b2.
$$
这个 $F$ 平方根奇性在有限区间仍属于 $L^1$，直接代回 (30.2) 或用推论 30.3 知它唯一。因 $a\ne0$，$F$ 在零端不有界，故没有同样的 $L^\infty$ 反演。这个结果与数据 $g$ 的延拓值 $g(0)=a\ne0$ 矛盾于有界密度的必要条件一致。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

对 $\rho(r)=r^2$，
$$
 \int_0^R|\rho(r)|^2r\,dr=\int_0^R r^5\,dr=R^6/6.
$$
变换后 $F(v)=R^2-v$，所以
$$
 \|F\|_{L^2(0,R^2)}^2=\int_0^{R^2}(R^2-v)^2\,dv=R^6/3,
$$
恰好是上述加权积分的两倍。由变量替换 $dv=-2r\,dr$ 可知这一关系不是普通 $dr$ 范数的关系。未加权的径向平方积分在本例为 $R^5/5$，不但数值不同，也具有不同的长度量纲；对于接近中心的奇异函数，是否带权甚至可能改变可积性。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

因 $|\cos(nx)|\le1$，每个 $F_n$ 都满足 $1-\eta\le F_n\le1+\eta$，且 $F_0=1$，所以统一严格正且一致有界。利用 Abel 算子的线性及定理 30.4，
$$
 \|\mathcal AF_n-\mathcal AF_0\|_\infty
 =\eta\|\mathcal A\cos(n\cdot)\|_\infty\le5\eta/\sqrt n\to0.
$$
另一方面 $\|F_n-F_0\|_\infty=\eta$，因为余弦在零点附近可以任意接近 $1$。因此数据越来越接近，但真实密度保持固定距离，两组候选密度又都非负。非负性是一种先验约束，却未禁止高频振荡，故不能单独保证对均匀数据误差的稳定反演。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

公共区间核差非正，绝对质量为
$$
 \int_0^x[(x-v)^{-1/2}-(x+h-v)^{-1/2}]dv
 =2\sqrt x-2\sqrt{x+h}+2\sqrt h.
$$
新增区间质量是 $2\sqrt h$，合计
$$
 L(x,h)=2\sqrt x-2\sqrt{x+h}+4\sqrt h.
$$
在 $x=0$ 得 $L(0,h)/\sqrt h=2$。令 $z=x/h$，则 $L(x,h)/\sqrt h=2\sqrt z-2\sqrt{z+1}+4$，当 $z\to\infty$ 时因 $\sqrt{z+1}-\sqrt z=1/(\sqrt{z+1}+\sqrt z)\to0$，比值趋于 $4$。所以对全区间统一估计时核差的质量不超过 $4\sqrt h$，而不能不加条件统一使用零端的较小常数 $2$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

若 $\alpha=1$（Lipschitz），取 $h_\delta=(\delta/M)^{2/3}$，上界为
$$
 \left(\frac12+\frac4\pi\right)M^{1/3}\delta^{2/3},
$$
下界为 $2^{-4/3}M^{1/3}\delta^{2/3}$。若 $\alpha=1/2$，则取 $h_\delta=\delta/M$，上界为
$$
 \left(\frac23+\frac4\pi\right)M^{1/2}\delta^{1/2},
$$
下界为 $2^{-5/4}M^{1/2}\delta^{1/2}$。这里均要求所选尺度及下界构造尺度分别不超过正文的区间限制。固定 $M$，当 $\delta\to0$ 时指数 $2/3$ 的误差比指数 $1/2$ 更快下降，说明更强的局部光滑性先验确实提高了统一恢复精度的数量级。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

无噪时向前差分为 $\frac1h\int_x^{x+h}(a+bv)\,dv=a+bx+bh/2$，偏差 $bh/2$；向后差分为 $a+bx-bh/2$，偏差相反。若 $x-h\ge0$、$x+h\le L$，中心差分
$$
 F_{\mathrm c}^\delta(x)=
 \frac{\mathcal Ag^\delta(x+h)-\mathcal Ag^\delta(x-h)}{2\pi h}
$$
在无噪时给对称窗口 $[x-h,x+h]$ 的平均，所以线性函数恰好恢复到 $a+bx$。两个噪声积分端点相距 $2h$，用定理 31.1 的核质量估计得到噪声绝对值不超过 $4\delta/(\pi\sqrt{2h})$。因此对于恰好线性的先验，中心差分可以去掉这一阶偏差；对一般仅 Hölder 的函数，不能从这一特例推断偏差也精确为零。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

$F_0=0$ 显然非负且 Hölder 半范数为零。对 $F_1=M(h-|x-x_0|)_+^\alpha$，内部的正部函数是 $1$-Lipschitz，非负幂函数满足 $|a^\alpha-b^\alpha|\le|a-b|^\alpha$（例如由 $(a+b)^\alpha\le a^\alpha+b^\alpha$），故
$$
 |F_1(x)-F_1(y)|\le M|x-y|^\alpha .
$$
它也非负，且在峰点等于 $Mh^\alpha$、在距峰点 $h$ 处等于零，所以 Hölder 半范数事实上恰为 $M$。若另要求 $F\ge c>0$，将二者改为 $F_0+c$ 和 $F_1+c$。加常数不改变 Hölder 半范数，二者都满足新下界。因 $\mathcal A$ 线性，两份数据同时加上 $2c\sqrt x$，数据差与函数差都保持原值；仍取共同中点数据就能使用定理 31.3 的完全相同论证，得到同一个误差下界。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

在 $x=0$，选择向前差分，
$$
 F_h^\delta(0)=\frac{\mathcal Ag^\delta(h)-\mathcal Ag^\delta(0)}{\pi h}
             =\frac{\mathcal Ag^\delta(h)}{\pi h}.
$$
它给出外缘密度近似，对噪声的核质量仅 $2\sqrt h$，故噪声放大界为 $2\delta/(\pi\sqrt h)$。在 $x=L$，选择向后差分
$$
 F_h^\delta(L)=\frac{\mathcal Ag^\delta(L)-\mathcal Ag^\delta(L-h)}{\pi h}.
$$
用练习 31.1 的公式，噪声核质量为 $2\sqrt{L-h}-2\sqrt L+4\sqrt h$，至多 $4\sqrt h$，故噪声项仍不超过 $4\delta/(\pi\sqrt h)$。两个无噪估计分别是 $F$ 在 $[0,h]$ 与 $[L-h,L]$ 上的平均，偏差均不超过 $M h^\alpha/(\alpha+1)$。所有积分只依赖于 $[0,L]$ 内的数据；通过选择单侧差分避免了任何区间外的外推。

</div>

## 第32章　给出区间上所有的矩，怎样知道它们确实属于一个非负测度

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

由 (32.1)，差分为 $a^r(1-a)^q\ge0$。对应测度为 $\delta_a$，唯一性由定理 32.1。$b_{nk}=\binom nk a^k(1-a)^{n-k}$，因此对应格点二项概率分布。若 $a=0$，全部质量在 $k=0$；若 $a=1$，全部质量在 $k=n$；两种端点情形每一个 $\mu_n$ 都恰为 $\mu$，无需极限。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

$m_r=\int_0^1 x^r dx$ 对应单位区间上的均匀概率测度。由 (32.2)，
$$
 b_{nk}=\binom nk\int_0^1 x^k(1-x)^{n-k}dx
 =\frac{n!}{k!(n-k)!}\frac{k!(n-k)!}{(n+1)!}
 =\frac1{n+1}.
$$
总质量为一。二阶矩为 $\sum_{k=0}^n (k/n)^2/(n+1)=(2n+1)/(6n)$（$n\ge1$），使用平方和公式。其极限为 $1/3$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

由 (32.5)，$\sum b_{nk} k/n=m_1$，$\sum b_{nk}k(k-1)/(n(n-1))=m_2$。因此
$$
 \int x^2d\mu_n
 =\frac{n-1}{n}m_2+\frac{m_1}{n}
 =m_2+\frac{m_1-m_2}{n}.
$$
偏差非负，因为 $m_1-m_2=\int x(1-x)d\mu\ge0$，且仅当测度质量全部集中于端点（包括零测度）时偏差为零。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

对有限测度上的两个平方可积函数 $x^{r/2}$ 与 $x^{r/2+1}$ 使用 Cauchy 不等式，即得 $(\int x^{r+1}d\mu)^2\le m_r m_{r+2}$。例 $m_0=1,m_1=1/2,m_2=0$，再令其余项全为零，是非负递减序列，但 $m_1^2=1/4>m_0m_2$，不可能来自这样的测度。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

将每个矩误差记为 $e_j$。由 (32.1)-(32.2)，
$$
 |\widetilde b_{nk}-b_{nk}|
 \le\binom nk\sum_{j=0}^{n-k}\binom{n-k}j\,|e_{k+j}|
 \le\delta\binom nk2^{n-k}.
$$
求和得到 $\sum_{k=0}^n|\widetilde b_{nk}-b_{nk}|\le\delta\sum_k\binom nk2^{n-k}=\delta3^n$。原来非负权重被可能有任意符号的误差扰动；这个最简单的上界随 $n$ 指数增大。即使原 $\mu_n$ 弱收敛，固定误差下也不能由此保证带噪权重的弱收敛或非负性。

</div>

## 第33章　有限矩代数上可以反解，为何 Hilbert 矩阵的误差却按指数放大

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

由 (33.1)，$p_2=\sqrt5(6x^2-6x+1)$，故 $a_2=\sqrt5(6m_2-6m_1+m_0)$。直接计算
$\int_0^1(6x^2-6x+1)dx=2-3+1=0$，
$\int_0^1 x(6x^2-6x+1)dx=3/2-2+1/2=0$，
所以同时与常数 $p_0$ 和一次多项式 $p_1$ 正交。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

$C_1=\left(\begin{smallmatrix}1&0\\-\sqrt3&2\sqrt3\end{smallmatrix}\right)$。由 (33.3)，
$$
 C_1^{\mathsf T}C_1
 =\begin{pmatrix}4&-6\\-6&12\end{pmatrix}.
$$
乘 $H_1$ 得第一行 $(4-3,-6+6)=(1,0)$，第二行 $(2-2,-3+4)=(0,1)$，验证为逆矩阵。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

误差 $\tilde a_n-a_n=\sum_{j=0}^n c_{nj}e_j$，三角不等式给绝对值上界 $\delta\sum|c_{nj}|$。令每个 $e_j=\delta\,\operatorname{sgn}(c_{nj})$（若系数为零则可选零），所有非零项同号，恰达到上界。若额外要求扰动后的矩必须属于某个非负测度或某一先验类，不能无条件选择这些误差符号，最大值可能改变。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

$R_N$ 的首项系数 $u_N=\binom{2N}{N}$。任意首一的 $N$ 次多项式可唯一写成 $q=R_N/u_N+r$，其中 $r$ 次数小于 $N$。正交性给
$$
 \|q\|_2^2=\|R_N/u_N\|_2^2+\|r\|_2^2
 \ge1/[(2N+1)u_N^2],
$$
等号唯一在 $r=0$ 取得。取该等号多项式的单项式系数向量 $v$，有 $\|v\|^2\ge1$（最高项系数一），故 Rayleigh 商 $v^{\mathsf T}H_Nv/\|v\|^2=\|q\|_2^2/\|v\|^2\le\|q\|_2^2$，最小本征值还不超过此商。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

取 $f_\pm=\pm R p_{N+1}/(N+2)^s$；两函数只有一个非零正交系数，满足 (33.6)。由 $p_{N+1}$ 与低次多项式正交，它们的已知矩均为零。任何估计量在相同数据下输出同一函数 $g$，由三角不等式 $\max(\|g-f_+\|_2,\|g-f_-\|_2)\ge\|f_+-f_-\|_2/2=R/(N+2)^s$。另一方面 (33.7) 在 $\delta=0$ 时，正交投影重构的误差上界恰为 $R/(N+2)^s$。故本题这个固定次数、无噪声的先验类中，精确最坏恢复误差尺度即该值。

</div>

## 第三十四章习题解答

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

由 (34.6)，允许 $4/25\le m_2\le2/5$。下端点方差为零，唯一测度是 $\delta_{2/5}$；上端点 $\int x(1-x)d\mu=0$，必须支撑在零、一两点，均值 $2/5$ 给一处质量 $2/5$、零处质量 $3/5$，故唯一测度为 $\tfrac35\delta_0+\tfrac25\delta_1$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

若存在该测度，则非负多项式 $(x-1/2)^2$ 的积分必非负。但用给定矩计算 $\ell_m((x-1/2)^2)=1/5-1/2+1/4=-1/20<0$，故无这样的非负测度。这恰对应 Hankel 矩阵非半正定的一个二次型证书。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

$d=3=2\cdot1+1$，对应
$$
 S_1=\begin{pmatrix}1/2&1/3\\1/3&1/4\end{pmatrix},\qquad
 T_1=\begin{pmatrix}1/2&1/6\\1/6&1/12\end{pmatrix}.
$$
两个首主子式均为 $1/2>0$，行列式分别为 $1/8-1/9=1/72$ 与 $1/24-1/36=1/72$，均正，故严格正定。也可直接识别为均匀测度相应非负权的正定 Gram 矩阵。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

$n=1$，$p=(1-x)x^2+x\cdot1^2$，即 $a_1=x,b_1=1$，次数均至多一。由相应的 $T_1,S_1$ 半正定条件，线性矩泛函对两项非负，故 $\ell_m(p)=m_2-m_3+m_1\ge0$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

半正定条件由定理34.3 给非负代表。因此总质量为 $m_0=0$；一个有限非负测度总质量零时，每个可测子集的质量都介于零和总质量零，故它只能是零测度。所有其他给定矩也必须为零。无需任何严格正定性。

</div>

## 第三十五章习题解答

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

$G_0=(2),b=(1/2)$，因而 $P_1=x-1/4$，唯一节点 $1/4$，权重为总质量二。最小二阶矩为 $b^TG_0^{-1}b=(1/2)^2/2=1/8$，即原子测度 $2\delta_{1/4}$ 的二阶矩。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

方程为 $a_0+a_1/2=-1/3$、$a_0/2+a_1/3=-1/4$，解得 $a_0=1/6,a_1=-1$。$P_2=x^2-x+1/6$，判别式 $1-4/6=1/3$，两节点 $(1\pm1/\sqrt3)/2$，均严格在零、一之间。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

$P_n^2$ 的次数恰为 $2n$，所有求积节点均为 $P_n$ 的根，所以求积和为零。原测度支撑至少 $n+1$ 个不同点，$P_n^2$ 不可能在整个支撑上都为零；取非零支撑点的邻域可得积分严格正。因此对这一具体的 $2n$ 次多项式不精确，排除全体 $2n$ 次及以下多项式的统一精确性。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

设候选测度的支撑点为 $y_1,\ldots,y_n$，定义首一多项式 $Q_n=\prod_i(x-y_i)$。因为它在候选支撑上恒零，所以对每个次数小于 $n$ 的 $q$，$\int Q_nq\,d\nu=0$。这个等式只涉及至多 $2n-1$ 阶矩，和原测度相同，因此 $Q_n$ 也满足 (35.1) 的唯一正交线性系统，得到 $Q_n=P_n$。故支撑点恰是 Gauss 节点，再由全部 $l_i$ 的积分（只涉及低阶矩）确定各点质量为 $w_i$，得到 $\nu=\mu_G$。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

矩阵 $G_1=\begin{pmatrix}1&1/2\\1/2&1/3\end{pmatrix}$，逆为 $\begin{pmatrix}4&-6\\-6&12\end{pmatrix}$，且 $b=(1/3,1/4)^T$。计算 $G_1^{-1}b=(-1/6,1)^T$，故 $b^TG_1^{-1}b=-1/18+1/4=7/36$。而 $19/100<7/36$（$19\cdot36=684<700$），由 (35.5) 不可能相容。这个矛盾只用一个非负平方多项式就足以证实。

</div>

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

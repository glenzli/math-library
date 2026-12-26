# 第四十七章　从平滑谱到缩小区间：GUE 的介观计数

要在越来越短的区间里数特征值，不能把固定宽度下的极限直接搬过来。一个可行的办法，是先令平滑宽度也变小，但使它仍足以控制随机波动；接着证明平滑所挪过区间边界的谱质量，比区间自身的质量尺度小。对 GUE，上一章的精确方程与 Ward 方差界允许我们把这两个要求同时满足到 $n^{-2/3}$ 以上的宽度。

## 47.1　由另一个根的位置消去误差中的虚部

令 $G_{\mathrm{sc}}(z)=\int (z-x)^{-1}\rho_{\mathrm{sc}}(x)\,dx$，其中
$$
\rho_{\mathrm{sc}}(x)=\frac1{2\pi}\sqrt{(4-x^2)_+}.
$$
对上半平面 $z=E+i\eta$，第七章证明中验证了 $1-zG_{\mathrm{sc}}+G_{\mathrm{sc}}^2=0$。$G_{\mathrm{sc}}$ 的虚部为负，另一根 $z-G_{\mathrm{sc}}$ 的虚部为正。继续用第四十六章的 $G_n,M_n$。

**定理 47.1（关于期望的稳定性和均方估计）。** 对任意实数 $E$、$\eta>0$、$n\ge1$，令 $A=(n^2\eta^3)^{-1}$，则
$$
|M_n(E+i\eta)-G_{\mathrm{sc}}(E+i\eta)|\le A,
\qquad
\mathbb E|G_n(E+i\eta)-G_{\mathrm{sc}}(E+i\eta)|^2\le A+2A^2.
\tag{47.1}
$$

**证明。** 将 (46.4) 的左端因式分解，结合定理 46.4 得
$$
|M_n-G_{\mathrm{sc}}|\,|M_n-(z-G_{\mathrm{sc}})|
\le -A\operatorname{Im}M_n .
$$
右侧非负。由于 $\operatorname{Im}M_n<0$ 且 $\operatorname{Im}(z-G_{\mathrm{sc}})>0$，第二个因子的模至少为 $-\operatorname{Im}M_n>0$。除掉这个量就得第一式。又 $-\operatorname{Im}G_{\mathrm{sc}}(E+i\eta)=\pi(P_\eta*\rho_{\mathrm{sc}})(E)$，其中 $P_\eta(x)=\eta/[\pi(x^2+\eta^2)]$ 的积分为一，所以 $-\operatorname{Im}G_{\mathrm{sc}}\le\pi\|\rho_{\mathrm{sc}}\|_\infty=1$。由第一式，$-\operatorname{Im}M_n\le1+A$。最后中心化平方模的正交分解给
$$
\mathbb E|G_n-G_{\mathrm{sc}}|^2
=\mathbb E|G_n-M_n|^2+|M_n-G_{\mathrm{sc}}|^2\le A(1+A)+A^2.
$$
证毕。

这里没有对 $E$ 作限制，也没有要求逐点同时控制随机误差；结论是逐点的均方界，其常数对 $E$ 一致。对于 $n^2\eta^3\to\infty$，它给出向半圆平滑密度的收敛。要去掉平滑，还需要下面的区间估计。

## 47.2　平滑宽度如何影响区间质量

记 $\mu_n=n^{-1}\sum_i\delta_{\lambda_i(H)}$，$P_\eta$ 沿用上节的 Poisson 核。任意有限闭区间 $I$ 的平滑质量为 $(P_\eta*\mu_n)(I)=\int_I\int P_\eta(E-x)\,d\mu_n(x)\,dE$；当 $I$ 长度为 $\ell$ 时，我们用 $\ell$ 作为归一化尺度。

**引理 47.2（区间边缘的去平滑估计）。** 存在绝对常数 $C$，使得当 $A=(n^2\eta^3)^{-1}\le1$、$\ell\ge\eta$ 时，
$$
\mathbb E\big|\mu_n(I)-(P_\eta*\mu_n)(I)\big|
\le C\eta\bigl(1+\log(\ell/\eta)\bigr).
\tag{47.2}
$$

**证明。** 定理 47.1 给 $-\operatorname{Im}M_n\le2$，第四十六章练习 46.3 的逐个谱点估计给出任意中心处半径 $\eta$ 的闭区间期望质量至多 $4\eta$。以这类区间覆盖任意有限区间 $J$，因此 $\mathbb E\mu_n(J)\le C_0(|J|+\eta)$，其中 $|J|$ 为长度；可取同一个 $C_0$，且有限个区间并的界可相加。

写 $I=[a,b]$，令 $\phi(x)=\int_I P_\eta(E-x)\,dE$，并记 $r(x)=\min(|x-a|,|x-b|)$。若 $x$ 在 $I$ 内，$|1-\phi(x)|$ 是核落在 $I$ 外的质量；若 $x$ 在外，$|\phi(x)|$ 是核落在 $I$ 内的质量。这两种贡献中的距离都至少为 $r(x)$，故总误差不超过 $1$，当 $r>0$ 时还不超过 $2\eta/(\pi r)$，来自 Cauchy 核的两尾积分。若 $x\notin I$ 且 $r(x)\ge\ell$，则用长度乘上核的最大值，还得到 $|\phi(x)|\le\eta\ell/(\pi r(x)^2)$。

将 $|\mathbf1_I-\phi|$ 对期望谱测度积分。距某个端点至多 $\eta$ 的部分由两个长度 $2\eta$ 的区间覆盖，贡献为 $O(\eta)$。在每一层 $2^k\eta<r\le2^{k+1}\eta$（只取 $r\le\ell$）中，期望质量为 $O(2^k\eta)$，而误差函数至多 $O(2^{-k})$，所以每层仍只贡献 $O(\eta)$。层数最多 $1+\log_2(\ell/\eta)$。余下的 $r>\ell$ 全在区间外：在 $2^j\ell<r\le2^{j+1}\ell$ 中，期望质量为 $O(2^j\ell)$，而误差至多 $O(\eta/(2^{2j}\ell))$，几何级数总和为 $O(\eta)$。由三角不等式，所得积分上界也控制 (47.2) 左端。证毕。

如果只在所有距离上一律用 $\eta/r$，远处的贡献就会被估得过大。利用区间自身的长度，远处核积分多出一个反距离因子，才使 (47.2) 的对数只依赖 $\ell/\eta$。

## 47.3　数回没有平滑的特征值

**定理 47.3（大于 $n^{-2/3}$ 的缩窗计数）。** 设确定的闭区间 $I_n$ 的长度 $\ell_n>0$ 满足 $\ell_n\to0$、$n^{2/3}\ell_n\to\infty$，其中点 $E_n\to E_0\in\mathbb R$。则
$$
\frac{\#\{i:\lambda_i(H)\in I_n\}}{n\ell_n}
\longrightarrow\rho_{\mathrm{sc}}(E_0)
\quad\text{在 } L^1\text{ 中}.
\tag{47.3}
$$
若 $E_0$ 位于 $(-2,2)$，则特征值数除以 $n\ell_n\rho_{\mathrm{sc}}(E_0)$ 依概率趋于一。

**证明。** 取 $\eta_n=\sqrt{n^{-2/3}\ell_n}$。由于 $n^{2/3}\ell_n\to\infty$，有 $\eta_n/\ell_n\to0$、$n^2\eta_n^3\to\infty$，故 (47.2) 除以 $\ell_n$ 后的上界趋零（用 $s\log(1/s)\to0$）。

对于平滑质量，先在 $I_n$ 积分，再使用定理 47.1 及 Cauchy–Schwarz，得到
$$
\frac1{\ell_n}\mathbb E\left|
(P_{\eta_n}*\mu_n)(I_n)-
\int_{I_n}(P_{\eta_n}*\rho_{\mathrm{sc}})(x)\,dx
\right|\le\frac1\pi\sqrt{A_n+2A_n^2}\longrightarrow0,
$$
其中 $A_n=(n^2\eta_n^3)^{-1}$。期望与积分可互换，因为每个 $n$ 的平滑密度有上界 $1/(\pi\eta_n)$。半圆密度连续、紧支撑，故一致连续；对 Poisson 核卷积，用 $|y|\le r$ 的一致连续性及 $|y|>r$ 的核尾积分趋零（固定 $r>0$ 先让 $\eta_n\downarrow0$），得到 $P_{\eta_n}*\rho_{\mathrm{sc}}$ 一致趋于 $\rho_{\mathrm{sc}}$。再用 $I_n$ 的中点与长度假设，确定性积分除以 $\ell_n$ 趋于 $\rho_{\mathrm{sc}}(E_0)$。合并两次误差即证 $L^1$ 收敛；若极限密度为正，再除以它即可。证毕。

这个证明给出了一个明确的介观区域，并没有触及平均间距 $1/n$ 的微观尺度。特别地，当 $E_0$ 是谱边或在谱支撑外时，(47.3) 的极限为零；它排除了以 $n\ell_n$ 为量级的大量谱点，并不声称区间内一颗都没有。

## 习题

[查看本章题解](SOLUTIONS.md#第四十七章)

<div data-mb-exercise="ch47-ex01">

**练习 47.1（虚部的符号为何有用）。** 对 $z=i\eta$，求半圆方程的两个根并确定 $G_{\mathrm{sc}}(i\eta)$。令 $w$ 的虚部严格为负，证明 $|w-(z-G_{\mathrm{sc}})|\ge-\operatorname{Im}w+\eta$。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2（两个候选宽度）。** 分别取 $\eta_n=n^{-1/2}$ 与 $\eta_n=n^{-3/4}$，算出 $A_n$ 的数量级，判断 (47.1) 能否保证均方误差趋于零。界变弱是否能证明更小宽度的均方误差不会趋零？

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3（原点附近缩窗）。** 对 $I_n=[-n^{-3/5}/2,n^{-3/5}/2]$，写出定理 47.3 证明中所取的 $\eta_n$，并给出 $I_n$ 中特征值数除以 $n^{2/5}$ 的极限和收敛方式。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4（固定远距离处的漏入质量）。** 在引理 47.2 的条件下，给定 $D\ge\ell$。不用引理的最终结果，直接用 $r(x)>D$ 上的二次尾衰减与期望区间质量界，证明这些谱点对 $(P_\eta*\mu_n)(I)$ 的期望贡献至多 $C\eta\ell/D$。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5（区间只比临界宽度大一个对数）。** 若 $\ell_n=n^{-2/3}\log n$，求证明选用的 $\eta_n$ 和两个误差上界的数量级。不需要估计半圆密度随 $E_n$ 的中心变化，只比较平滑误差与随机迹误差。

</div>

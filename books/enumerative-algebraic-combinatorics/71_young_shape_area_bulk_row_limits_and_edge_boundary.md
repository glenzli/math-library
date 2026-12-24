# 第七十一章　回到普通行列坐标：内部行长极限、面积收敛与最长行的边界问题

俄罗斯坐标中的极限曲线给出了 Plancherel 杨图的统一宏观形状。但通常观察杨图时，仍是沿水平行或竖直列来阅读：例如第 $\lfloor y\sqrt n\rfloor$ 行有多长，或者归一化杨图与极限区域之间有多大的面积差。这些问题可以从已经证明的密度与边界收敛继续得到精确结论。同时必须注意，统一的俄罗斯边界收敛对靠近坐标轴的极细长条并不敏感，因而不能直接推出最长行的精确边缘位置。本章先将极限曲线反变换，证明所有固定正高度的行长和列长收敛，再给出最长行的下界与一个独立的上界，以明确形状定理和边缘定理之间的差别。

## 71.1 普通坐标中的参数曲线

沿用[第七十章的极限曲线](70_plancherel_russian_profile_uniform_limit_shape.md)，俄罗斯坐标 $(u,v)$ 的反变换是
$x=(v+u)/2,\ y=(v-u)/2$。因此在普通坐标中，归一化极限外边界由参数曲线给出
$$
 x(u)=\frac{\Omega(u)+u}{2},\qquad
 y(u)=\frac{\Omega(u)-u}{2},\qquad -2\le u\le2,
$$
其中
$$
 \Omega(u)=\frac2\pi\bigl(u\arcsin(u/2)+\sqrt{4-u^2}\bigr).
$$
对 $-2<u<2$ 直接求导，交叉出现的 $u/\sqrt{4-u^2}$ 项抵消，得到
$$
 \Omega'(u)=\frac2\pi\arcsin(u/2).
$$
因此在这个开区间，$-1<\Omega'(u)<1$；故
$$
 x'(u)=\tfrac12(1+\Omega'(u))>0,\qquad
 y'(u)=\tfrac12(\Omega'(u)-1)<0.
$$
参数曲线严格向右下方走，从 $(0,2)$ 连接到 $(2,0)$。从而对每个 $0<y<2$，存在唯一 $u$ 使 $y(u)=y$，定义极限的行长度函数
$$
 L(y)=x(u),\qquad L(y)=0\quad(y\ge2).
$$
它在正半轴上连续且非增，并满足 $\lim_{y\downarrow0}L(y)=2$。由于 $\Omega$ 是偶函数，反射交换 $x,y$，故同一函数也描述极限列长。在对角线 $x=y$ 上取 $u=0$，有 $x(0)=y(0)=2/\pi$。

## 71.2 归一化形状的面积收敛

设 $\lambda=\lambda^{(n)}$ 为随机杨图，并在其原坐标中以尺度 $1/\sqrt n$ 归一化，所得区域为 $D_n$，面积为一。令 $D$ 为由上面参数曲线和两坐标轴围成的区域；这就是俄罗斯坐标中截面 $|u|\le v\le\Omega(u)$ 对应的区域，其面积也是一。

上一章证明连续内容密度 $g_n$ 在概率中一致收敛到 $g=(\Omega-|u|)/2$，并在概率中弱收敛。对固定的 $R>2$，在 $[-R,R]$ 上的绝对差积分不超过 $2R\sup|g_n-g|$，故趋零。区间外 $g=0$，且 $g_n$ 在此处的质量由弱收敛趋零。所以
$$
 \int_{\mathbb R}|g_n(u)-g(u)|\,du
   \xrightarrow{\mathrm P}0 .
$$
由于两个区域在俄罗斯坐标的每条垂直截面都从同一个高度 $|u|$ 开始，其对称差的截面长度是边界高度的绝对差。变回普通坐标时面积 Jacobian 为 $1/2$，因此
$$
 |D_n\triangle D|=
 \frac12\int|\overline\omega_{\lambda}(u)-\Omega(u)|\,du
 =\int|g_n(u)-g(u)|\,du\xrightarrow{\mathrm P}0.
$$
于是也可以在普通坐标中水平切片，得到行长度函数的积分收敛。令
$$
 L_n(y)=\frac{\lambda_{\lfloor y\sqrt n\rfloor+1}}{\sqrt n},
 \qquad y\ge0 ,
$$
缺失行长按零计。除有限个分界高度外，它恰是 $D_n$ 的水平截面长度；每条截面均从 $x=0$ 开始，故
$$
 \int_0^\infty |L_n(y)-L(y)|\,dy
 =|D_n\triangle D|\xrightarrow{\mathrm P}0.
$$

## 71.3 正高度行长的逐点极限

$L_n$ 是非增函数，而 $L$ 在每个正高度连续。固定 $y_0>0$ 及任意 $\varepsilon>0$，由 $L$ 连续，取 $\delta\in(0,y_0)$ 使 $|L(y)-L(y_0)|<\varepsilon/2$ 对 $|y-y_0|<\delta$ 成立。如果 $L_n(y_0)>L(y_0)+\varepsilon$，则非增性使 $L_n(y)\ge L_n(y_0)$ 在左区间 $(y_0-\delta,y_0)$ 上成立，所以该区间贡献绝对差积分至少 $\delta\varepsilon/2$。如果 $L_n(y_0)<L(y_0)-\varepsilon$，则在右区间同样得到该下界。积分误差在概率中趋零，故两种偏差事件的概率均趋零。于是
$$
 \frac{\lambda^{(n)}_{\lfloor y_0\sqrt n\rfloor+1}}{\sqrt n}
 \xrightarrow{\mathrm P}L(y_0).
$$
对列长也同理，或者直接利用 Plancherel 分布对杨图转置的对称性。特别地，对于固定 $0<y_0<2$，极限为严格正的行长度；对于固定 $y_0\ge2$，极限为零。但后者只说明该高度处的归一化行长趋零，不保证所有更高行完全消失。

## 71.4 最长行为什么还不是本章的精确边缘定理

由 $L_n(0)\ge L_n(y_0)$ 以及 $L(y_0)\to2$ 当 $y_0\downarrow0$，可以得出最长行的单侧结论：对每个 $\varepsilon>0$，
$$
 \Pr(\lambda_1^{(n)}/\sqrt n <2-\varepsilon)\longrightarrow0 .
$$
最长列也一样。但仅凭已经证明的形状收敛，不能得出相反方向的精确上界。

为看清这一点，设有一列确定的杨图，其俄罗斯归一化边界趋于 $\Omega$，面积为 $n$。将第一行延长到至少 $\lceil3\sqrt n\rceil$（若原来已经超过则不变）。最多添加 $O(\sqrt n)$ 个格，新的面积 $n'=n+O(\sqrt n)$。先仍用 $\sqrt n$ 归一化，两图的面积对称差为 $O(n^{-1/2})$，且其投影面积密度的 Lipschitz 常数保持统一（扩张图尚未重新归一化，此时投影总质量为 $n'/n$）。由这些截面密度差的积分很小与 Lipschitz 性，最大差也趋零：若某处差不少于固定 $\varepsilon$，则邻近固定长度区间的绝对差积分也不会趋零。之后再改用 $\sqrt{n'}$ 归一化，比例 $\sqrt{n'/n}\to1$；极限密度连续且紧支撑，仍给一致极限 $\Omega$。但新图的第一行归一化长度至少渐近为三。这说明薄的长条能改变边缘端点而不改变统一宏观曲线。

可以为真正的随机 Plancherel 杨图提供一个较粗而独立的上界。由 RSK 的排列双射，均匀随机排列诱导的形状服从 Plancherel 分布，而其最长递增子序列长度为第一行长（见[行插入与排列](08_young_tableau_row_insertion_and_permutations.md)及[Greene 定理](57_greene_disjoint_subsequences_and_shape_recovery.md)）。若 $L_{\mathrm{inc}}$ 是长度为 $n$ 的随机排列最长递增子序列长度，固定 $m$ 个递增下标，其相对数值次序均匀，因此它们恰呈递增的概率是 $1/m!$。对全部下标组取并集界：
$$
 \Pr(L_{\mathrm{inc}}\ge m)
 \le\frac{\binom nm}{m!}
 \le\frac{n^m}{(m!)^2}
 \le\left(\frac{e^2n}{m^2}\right)^m .
$$
最后一步由 $\log(m!)\ge\int_1^m\log x\,dx$ 得 $m!\ge(m/e)^m$。所以对任何固定 $\varepsilon>0$，令 $m=\lceil(e+\varepsilon)\sqrt n\rceil$，可得最长行超过该尺度的概率趋零，最长列由转置对称性也相同。结合此前下界，我们已知宏观边缘至少接近二且不超过较粗的 $e+\varepsilon$ 高概率尺度。精准的 $\lambda_1/\sqrt n\to2$ 及更细边缘波动需要额外信息；不应将这些尚未在此证明的结论混入已经完成的一致形状定理。

## 习题

<div data-mb-exercise="ch71-ex01">

计算极限参数曲线在 $u=-2,0,2$ 时的三个坐标点，证明它关于直线 $x=y$ 对称，并检验对角线截距。

</div>

<div data-mb-exercise="ch71-ex02">

在俄罗斯坐标中解释为何归一化图形对称差的面积恰等于 $\int|g_n-g|$，再说明这一面积也等于普通坐标行长度函数的绝对差积分。

</div>

<div data-mb-exercise="ch71-ex03">

证明对于非增函数列，如果其与某在 $y_0>0$ 处连续的非增函数的 $L^1$ 距离趋于零，则该点处的值必收敛。要求给出两种偏差的积分下界。

</div>

<div data-mb-exercise="ch71-ex04">

利用内部行长的概率极限证明最长行归一化长度的下侧界
$\Pr(\lambda_1^{(n)}/\sqrt n<2-\varepsilon)\to0$，并解释为什么不能同样用非增性得上侧界。

</div>

<div data-mb-exercise="ch71-ex05">

对均匀随机排列，证明长度 $m$ 的递增子序列数量的期望为 $\binom nm/m!$，从中推导本章的粗上界；再明确指出该界是否足以证明精确边缘常数二。

</div>

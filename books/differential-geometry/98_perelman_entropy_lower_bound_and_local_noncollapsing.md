# 第九十八章　Perelman 熵下界与局部体积不塌缩

在 Ricci 流中，曲率增大与局部尺度缩小可能同时发生。研究曲率尺度下的重标极限时，还须控制观察区域的体积，防止出现局部塌缩。本章从 Perelman 熵单调性及初始 Sobolev 不等式出发，建立有限时间区间内以局部标量曲率上界为条件的不塌缩估计。

## 98.1 Perelman 熵的平方函数表示

设 $M^n$ 为非空紧闭连通黎曼流形，$n\ge3$，$g(t)$ 为在 $0\le t\le T$ 上给定的光滑正向 Ricci 流。第四十七章定义 Perelman 熵
$$
 \mathcal W(g,f,\tau)
 =\int_M[\tau(R+|\nabla f|^2)+f-n](4\pi\tau)^{-n/2}e^{-f}\,dV,
 \qquad \tau>0 .
$$
质量约束 $\int_M (4\pi\tau)^{-n/2}e^{-f}dV=1$ 可通过严格正平方函数 $\phi=(4\pi\tau)^{-n/4}e^{-f/2}$ 表达。此时 $\int\phi^2dV=1$，且 $f=-\log\phi^2-\tfrac n2\log(4\pi\tau)$。代回公式，得到

由 $d\phi=-\tfrac12\phi\,df$，直接有 $|\nabla f|^2\phi^2=4|\nabla\phi|^2$；熵项则由 $f=-\log\phi^2-(n/2)\log(4\pi\tau)$ 与归一质量确定。反向由严格正光滑归一的 $\phi$ 定义 $f$，两变量形式因此等价。
$$
 \boxed{
 \mathcal W(g,f,\tau)=
 4\tau\int|\nabla\phi|^2dV+\tau\int R\phi^2dV
  -\int\phi^2\log\phi^2dV-\frac n2\log(4\pi\tau)-n.
 }
 \tag{98.1}
$$
记 $\mu(g,\tau)$ 为上述正光滑归一函数上的下确界；第四十七章已证明
$$
 \mu(g(t),\tau)\ge\mu(g(0),t+\tau)
 \tag{98.2}
$$
（将第 47.2 节的剩余尺度变量取为 $t+\tau-s$，$s$ 从 $0$ 到 $t$。）为了使用该不等式得到统一局部几何估计，先需对初始度量的 $\mu$ 建立在 $\tau\downarrow0$ 时仍有效的下界。

## 98.2 初始度量的一致小尺度熵下界

固定 $g_0=g(0)$。对于 $n\ge3$，令 $p=2n/(n-2)$。由《数学分析》第 107.3 节欧氏 Sobolev 不等式，在紧流形上可得某常数 $C_S>0$ 使
$$
 \|\phi\|_{L^p(g_0)}^2
 \le C_S\left(\int|\nabla\phi|^2dV_0+\int\phi^2dV_0\right).
 \tag{98.3}
$$
简要说明从欧氏结论到此式的构造：取有限光滑坐标图覆盖，配以紧支撑于各图内的单位分解 $\chi_i$。图的紧支撑上度量、逆度量与坐标体积密度和 Euclidean 标准都一致双边可比；对各个 $\chi_i\phi$ 在 Euclidean 坐标中的零延拓使用 Sobolev，不等式的右端由 $|\nabla(\chi_i\phi)|\le|\chi_i\nabla\phi|+|\nabla\chi_i||\phi|$ 控制。再利用 $\phi=\sum_i\chi_i\phi$ 的 $L^p$ 三角不等式、有限和的 Cauchy–Schwarz，便给 (98.3) 的某个有限 $C_S$。额外的 $L^2$ 项不能简单去掉：闭流形上的非零常数梯度为零。

具体地，有限坐标分解可以取非负 $\chi_i$ 且 $\sum_i\chi_i=1$。有限支撑上的等价常数给逐项 $\|\chi_i\phi\|_{L^p(g_0)}\le C_i(\|\nabla\phi\|_{L^2(g_0)}+\|\phi\|_{L^2(g_0)})$，再按三角不等式求和并平方，所得常数只依赖固定度量和所选有限覆盖。

若 $\phi>0$ 且 $\|\phi\|_2=1$，在概率测度 $\phi^2dV_0$ 下使用 Jensen 的对数凹性，
$$
 \begin{aligned}
 \int\phi^2\log\phi^2dV_0
 &=\frac2{p-2}\int \log(\phi^{p-2})\phi^2\,dV_0\\
 &\le\frac2{p-2}\log\int\phi^p\,dV_0
   =\frac n2\log\|\phi\|_p^2 .
 \end{aligned}
$$
令 $E=\int|\nabla\phi|^2dV_0$，取 $A\ge0$ 使初始标量曲率 $R_0\ge-A$，将 (98.3) 代入 (98.1) 得

系数的简化使用 $p/(p-2)=n/2$，即 $\frac2{p-2}\log\int\phi^p=\frac p{p-2}\log\|\phi\|_p^2$；因此 $n/2$ 的精确对数系数与尺度项抵消，不能随意换成更大的常数仍保持同样的小尺度下界。
$$
 \mathcal W(g_0,f,\tau)
    \ge4\tau E-A\tau-\frac n2\log(C_S(E+1))
                           -\frac n2\log(4\pi\tau)-n.
$$
用 $z=\tau(E+1)>0$，右端为
$$
 4z-\frac n2\log z-(4+A)\tau-\frac n2\log(4\pi C_S)-n.
$$
函数 $4z-(n/2)\log z$ 在 $z=n/8$ 取得有限全局最小值 $n/2-(n/2)\log(n/8)$。由此，对任何给定的尺度上限 $S>0$，可取
$$
 m_*=\frac n2-\frac n2\log(n/8)-(4+A)S
                           -\frac n2\log(4\pi C_S)-n
 \tag{98.4}
$$
故 $\mu(g_0,\tau)\ge m_*$ 对所有 $0<\tau\le S$ 成立。该下界依赖初始 Sobolev 常数、初始标量曲率下界及尺度上限，而在 $\tau\downarrow0$ 时保持一致有效。

现在给定观察半径上限 $r_0>0$，取 $S=T+r_0^2$。由 (98.2) 得
$$
 \boxed{\mu(g(t),\tau)\ge m_*
                  \quad(0\le t\le T,\ 0<\tau\le r_0^2).}
 \tag{98.5}
$$
由此，初始度量所确定的同一熵下界可用于后续光滑时刻的全部指定小尺度。

## 98.3 二进制半径选择与体积比

在某个固定时刻 $t$，记 $B(x,r)$ 为当前度量的开测地球，$V(r)=\operatorname{Vol}(B(x,r))$。设 $0<r\le r_0$，并在该球上有标量曲率上界 $R\le r^{-2}$。目标是证明 $V(r)\ge\kappa r^n$，其中 $\kappa>0$ 只依赖 (98.5) 的统一数据。

利用球内截断函数测试 $\mathcal W$ 时，梯度能量须得到控制；若内球体积 $V(r/2)$ 相对于外球过小，则粗梯度估计不再一致。为此引入一列二进制缩小的球半径：
$$
 r_j=2^{-j}r,\qquad D_j=\frac{V(r_j)}{r_j^n}.
$$
由固定光滑黎曼度量在一点的正常坐标体积小球极限（第十六章），$D_j\to\omega_n$，这里 $\omega_n$ 为 Euclidean 单位 $n$ 球体积。若 $D_0\ge\omega_n$，已有统一的正下界。若 $D_0<\omega_n$，就不可能所有 $D_{j+1}<D_j$；取首次 $D_{j+1}\ge D_j$，令 $s=r_j$，则

在取第一个这样的整数时，之前各次严格下降，故 $D_j\le D_0$；若从未出现非减的一步，所有项均不超过 $D_0<\omega_n$，不可能趋于 $\omega_n$。这里使用的是极限严格大于初值，而不是单纯极限为正。
$$
 \frac{V(s)}{s^n}\le\frac{V(r)}{r^n},\qquad
 V(s/2)\ge2^{-n}V(s),\qquad R\le s^{-2}\ \text{于 } B(x,s).
 \tag{98.6}
$$
最后一项利用 $s\le r$ 及大球中的标量曲率上界。此半径选择只依赖于小球体积极限和二进制尺度，不预设整个球系的体积倍增性质。

## 98.4 截断函数与不塌缩下界

令 $\psi$ 为按当前距离 $d(x,\cdot)$ 构造的径向 Lipschitz 截断，在 $B(x,s/2)$ 等于一，距离在 $[s/2,s]$ 上线性从一降至零，球外为零。距离函数为 $1$-Lipschitz，故几乎处处 $|\nabla\psi|\le2/s$（在局部坐标由 Lipschitz 函数的几乎处处可微性及距离范数约束）。令 $N^2=\int\psi^2dV$、$\phi=\psi/N$。结合 (98.6)，

在固定半径球外 $\psi=0$，弱梯度在该零值集合上几乎处处为零；这是 Lipschitz 函数在常值集合上弱梯度几乎处处消失的标准性质。因此即使不另对距离球面的面积作正则性假设，梯度积分也可用开球体积 $V(s)$ 控制。归一化因子 $N>0$ 由内球体积正性保证。
$$
 V(s/2)\le N^2\le V(s),\qquad
 \int|\nabla\phi|^2dV\le\frac{4V(s)}{s^2V(s/2)}\le\frac{4\cdot2^n}{s^2}.
$$
又 $\int R\phi^2\le s^{-2}$，因为曲率项只取球内非零部分。熵项由球上的归一体积测度使用凸函数 $z\log z$ 的 Jensen 不等式：
$$
 \int_{B(x,s)}\phi^2\log(\phi^2)\,dV
     \ge -\log V(s).
$$
零点使用连续定义 $0\log0=0$。

我们可以将这类测试函数用于 $\mu$ 的上界。虽然原来 (98.1) 定义于严格正光滑函数，但非负 Lipschitz 归一函数可在有限坐标图中卷积光滑化并拼接，得到非负光滑函数一致收敛且在 $H^1$ 中收敛；具体地，在各图上先用非负单位分解切断，再将各个零延拓与非负光滑近似恒等卷积，然后在原区域累加。有限覆盖、度量与 Euclidean 范数可比保证全局收敛；给近似加一个趋于零的正常数后再除以 $L^2$ 范数，得到严格正光滑归一函数。其动能和曲率项收敛，熵项因函数一致有界且 $z^2\log z^2$ 在零延拓连续而收敛。因此 $\mu(g(t),s^2)$ 不超过 (98.1) 对该截断函数的极限值。

平滑近似时可在每个坐标支撑内部选有正距离的稍大紧图域，使卷积支撑仍留在图内。近似函数不必严格支撑在原测地球：固定时刻闭流形上的 $R$ 有界，故曲率积分收敛至原截断函数的球内积分，再对极限使用球内曲率上界即可。这样并未假定平滑近似所在的较大区域也满足同一个曲率上界。

代入 $\tau=s^2$，得到
$$
 \begin{aligned}
 m_*\le\mu(g(t),s^2)
 &\le 16\cdot2^n+1+\log V(s)-\frac n2\log(4\pi s^2)-n\\
 &=16\cdot2^n+1-\frac n2\log(4\pi)-n+\log\frac{V(s)}{s^n}.
 \end{aligned}
$$
于是 $V(s)/s^n\ge\exp(m_* -16\cdot2^n-1+\frac n2\log(4\pi)+n)$。由 (98.6) 回到原半径，结合原来 $D_0\ge\omega_n$ 的情况，选
$$
 \kappa=\min\left(\omega_n,\
 \exp\left(m_*-16\cdot2^n-1+\frac n2\log(4\pi)+n\right)\right)>0 .
$$
最终证明
$$
 \boxed{\operatorname{Vol}_{g(t)}B(x,r)\ge\kappa r^n
 \quad\text{若 }0<r\le r_0,\ R\le r^{-2}\text{ 于该球}.}
 \tag{98.7}
$$
这是紧致无边界有限时间 Ricci 流上的局部不塌缩估计，其条件为球内标量曲率上界，常数不求最佳。该估计仅给出观察尺度下的体积下界；注入半径、完整曲率张量上界及非紧光滑极限的紧性需要其他几何与分析估计。

![短周期平坦三维环面的球截面识别与精确体积比](figures/98_flat_torus_short_period_collapse.svg)

练习98.5给出不依赖曲率增长的塌缩例子。取 $n=3$，半径 $r=1/4$，两个长周期为2，短周期为 $\epsilon$。在短因子的基本区间中，球的截面面积为 $\pi(r^2-z^2)$，故当 $0<\epsilon\le2r$ 时 $V(r)/r^3=\pi(\epsilon/r-(\epsilon/r)^3/12)$；当 $\epsilon\ge2r$ 时为 $4\pi/3$。图示短周期缩小时精确体积比趋于零，尽管各度量均平坦；这说明不塌缩常数不能脱离初始几何统一选取。

## 习题

<div data-mb-exercise="ch98-ex01">

**练习 98.1。** 在固定闭度量 $g$ 上，取归一常函数 $\phi=\operatorname{Vol}(M)^{-1/2}$，算出 (98.1) 的值。为什么这个测试只能给 $\mu$ 上界，即使它在 $\tau\downarrow0$ 时趋向正无穷也不能用于证明熵下界？

</div>

<div data-mb-exercise="ch98-ex02">

**练习 98.2。** 对固定初始度量 $g_0$，把 (98.3) 和概率测度下 Jensen 的不等式重新组合，求 (98.4) 中的标量最小值，并检查 $m_*$ 与 $\tau$ 无关。

</div>

<div data-mb-exercise="ch98-ex03">

**练习 98.3。** 在 (98.6) 的半径选择中证明，若 $D_0<\omega_n$，一定能找到首次 $D_{j+1}\ge D_j$ 的有限整数 $j$。进一步证明此结论只依赖其极限严格大于初值（在本题中极限为正），不要求全部半径都有统一体积倍增常数。

</div>

<div data-mb-exercise="ch98-ex04">

**练习 98.4。** 对一个满足 $\operatorname{Vol}_g B_g(x,r)\ge\kappa r^n$ 且 $R_g\le r^{-2}$ 的球，令 $g'=a g$（$a>0$）。验证相应球的两个不等式在 $r'=\sqrt a\,r$ 后仍成立，且 $\kappa$ 不变。

</div>

<div data-mb-exercise="ch98-ex05">

**练习 98.5。** 在固定维数 $n\ge3$ 下考虑静止平坦矩形环面 $M_\epsilon=(\mathbb R/\epsilon\mathbb Z)\times(\mathbb R/2\mathbb Z)^{n-1}$。固定 $r=1/4$，证明其 $r$ 球体积与 $r^n$ 的比值可趋于零，尽管标量曲率恒为零。解释为何这不反驳 (98.7) 的证明。

</div>

[查看本章题解](SOLUTIONS.md#第九十八章)

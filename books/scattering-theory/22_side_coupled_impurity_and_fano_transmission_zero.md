# 第二十二章　主链没有断，为什么接上一个旁支就能让透射归零

如果一条均匀链能让平面波自由通过，在链的旁边接一个振子，似乎最多只是多开一条路，主路不至于被切断。然而旁支会把响应送回主链，它与原来的波叠加，可能在连接点恰好消掉振幅。本章求解一个只有一个旁支自由度的离散模型，说明全反射不是吸收，也不是主链发生断裂；再用同一公式找出弱耦合时凹口宽度的正确数量级。

## 22.1　自由链传播，旁支的自由频率不等于入射波数

沿用[第二十章](20_lattice_green_function_and_single_defect_bound_state.md)的无限链，设跳跃参数 $J>0$。主链振幅为 $u_n$，$n\in\mathbb Z$；旁支振幅为 $a$，自身能量 $\varepsilon\in\mathbb R$。只在 $n=0$ 耦合，两方向均用同一个非零实数 $\gamma$，使总算子自伴。在定态能量 $E$ 下，
$$
 \begin{aligned}
 E u_n&=-J(u_{n+1}+u_{n-1})+\gamma a\,\delta_{n0},\\
 (E-\varepsilon)a&=\gamma u_0 .
 \end{aligned}\tag{22.1}
$$
一格取作单位长度，取时间相位 $e^{-iEt}$。在传播带内写
$$
 E=-2J\cos k,\quad 0<k<\pi,\qquad v=E'(k)=2J\sin k>0.
$$
左入射单位振幅的解用 $u_n=e^{ikn}+r e^{-ikn}$（$n\le0$）、$u_n=t e^{ikn}$（$n\ge0$）表示。两式在同一格上必须一致，所以 $u_0=t=1+r$。这里 $r,t$ 是复振幅，不是能流比例。

对于一段右行平面波 $b e^{ikn}$，向右流量 $j_n=2J\operatorname{Im}(\bar u_n u_{n+1})$ 等于 $v|b|^2$。左边两列相反的波叠加时，交叉项对虚部无贡献，得到入射减去反射。两个端口是同一主链，因此速度因子相同，反、透射比例确实分别为 $|r|^2$ 与 $|t|^2$。

## 22.2　保留旁支原方程，才能看清正好共振的一点

**定理 22.1（旁支导致的完全反射）。** 对 $|E|<2J$，令 $\Delta=E-\varepsilon$。散射振幅与透射比例为
$$
 r=\frac{-i\gamma^2/v}{\Delta+i\gamma^2/v},\qquad
 t=\frac{\Delta}{\Delta+i\gamma^2/v},\qquad
 T(E)=\frac{v^2\Delta^2}{v^2\Delta^2+\gamma^4}.
 \tag{22.2}
$$
在传播带内，$|r|^2+|t|^2=1$，且 $\varepsilon$ 也在带内时，$E=\varepsilon$ 是唯一正好全反射的能量。

**证明。** 将 $u_{\pm1}$ 代入零点方程，再用 $E=-J(e^{ik}+e^{-ik})$，得到 $iv r=\gamma a$。用另一个方程 $\Delta a=\gamma(1+r)$，先乘 $\Delta$ 而不除它，得到
$$
 (iv\Delta-\gamma^2)r=\gamma^2.
$$
对实能量且 $\gamma\ne0$，分母不为零，故解成立，包括 $\Delta=0$；再用 $t=1+r$ 得 (22.2)。两振幅模平方的分子之和是同一个分母，且带内 $v>0$，所以得到守恒与全反射的判别。$\square$

离开 $\varepsilon$ 时可以消去 $a$，等价于在 $n=0$ 放一个能量依赖的点势
$$
 V(E)=\frac{\gamma^2}{E-\varepsilon}.
$$
不过不能在 $E=\varepsilon$ 用这一消元。原方程在那里直接给出 $u_0=0,\ r=-1,\ t=0,\ a=-iv/\gamma$。主链上的入射、反射振幅在连接点抵消，旁支仍可以振动；它并不把能量持续吸走。由于总系统是无耗散的，没通过的流量全部返回左边。

## 22.3　耦合很弱时，零点为什么还在

**命题 22.2（带内固定旁支能量的凹口尺度）。** 固定 $|\varepsilon|<2J$，令 $v_0=\sqrt{4J^2-\varepsilon^2}>0$。当 $\gamma\to0$ 且 $\gamma\ne0$，对任意有界的实参数区间，
$$
 T\!\left(\varepsilon+\frac{\gamma^2}{v_0}x\right)
 \ \longrightarrow\ \frac{x^2}{1+x^2}
 \quad\text{一致收敛}.
 \tag{22.3}
$$

**证明。** 在这样的区间，随着 $\gamma\to0$，各个相应能量最终都留在带内，且 $v(E)/v_0\to1$ 一致成立。将 $\Delta=\gamma^2 x/v_0$ 代入 (22.2)，分子分母同时除以 $\gamma^4$，得到 $x^2(v/v_0)^2/[1+x^2(v/v_0)^2]$，即有结论。$\square$

因此小耦合让全反射区变窄，并不抬高最低点。在固定 $E\ne\varepsilon$ 上先令 $\gamma\to0$，透射趋于一；对每个非零 $\gamma$ 固定在 $E=\varepsilon$ 上，透射仍为零。把 $\gamma$ 直接设成零时，旁支彻底与主链断开，主链的透射才处处等于一。这两个极限不能互换。当 $\varepsilon$ 正好在带边时 $v_0=0$，也不能把这个尺度结论照搬过去。

这个单点模型常用来解释离散模式与传播通道干涉造成的 Fano 透射凹口。本例没有另加背景散射，放大后的极限曲线是对称的，不应把它当作所有 Fano 线形。旁接有限网络的离散模型与透射零，可参见 [Miroshnichenko 与 Kivshar 的原研究](https://doi.org/10.1103/PhysRevE.72.056611)。

## 习题

<div data-mb-exercise="ch22-ex01">

**22.1　从差分演化算主链流量。** 对没有侧支的格点，用 $i\dot u_n=-J(u_{n+1}+u_{n-1})$ 证明 $\partial_t|u_n|^2=j_{n-1}-j_n$。将左侧入射和反射叠加代入，核对流量的交叉项没有虚部。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2　正好共振为什么不能除以失谐。** 在 $E=\varepsilon$ 且 $|\varepsilon|<2J$ 时直接解 (22.1) 的连接条件。给出 $r,t,a$ 及两侧流量。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3　带外的旁支能量有没有带内透射零。** 若 $|\varepsilon|>2J$，证明带内 $0<T(E)<1$，并求两个带边的单侧透射极限。说明这个极限与一个带内的透射零有什么区别。

</div>

<div data-mb-exercise="ch22-ex04">

**22.4　凹口附近的两个半透射点。** 固定带内 $\varepsilon$，证明对充分小的非零 $\gamma$，在 $\varepsilon$ 的某个固定小邻域内，$T=1/2$ 在左右两侧各有一个解，且 $E_\pm=\varepsilon\pm\gamma^2/v_0+O(\gamma^4)$。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5　损失的流量去了哪里。** 定义由零格流入旁支的瞬时流量，并写零格和旁支的两条概率守恒式。在实能量定态中，即使旁支振幅非零，证明这一路净流量仍为零。

</div>

[查看习题解答](SOLUTIONS.md#第二十二章)

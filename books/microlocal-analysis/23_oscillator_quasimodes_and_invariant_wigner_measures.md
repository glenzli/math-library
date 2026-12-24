# 第二十三章　能量落在一条圆上，为什么还不一定均匀

把一列简谐振子状态的能量压到同一个数，相空间里就只剩下一个能量壳。对于一维振子，这个壳是一条圆，但“粒子都在圆上”和“圆上的每一段同样常见”不是同一件事。区别来自近似本征方程的误差有多小：只要误差趋零就能定位能量，要仅凭误差大小保证状态在固定时间内只差一个整体相位，则需要把误差压到比半经典尺度还小。两级相邻的振子本征函数恰好提供一个可算例子。它们的能量差已经趋零，叠在一起却仍可留下一个方向性的偏向。

## 23.1 缩放后的振子与近似本征向量

在 $\mathbb R^d$ 上令
$$
 H_h=\tfrac12(-h^2\Delta_x+|x|^2),\qquad P(q,p)=\tfrac12(|q|^2+|p|^2).
$$
沿用第二十一章的归一化 Hermite 基 $h_n$。一维的归一化本征函数是 $u_{n,h}(x)=h^{-1/4}h_n(x/\sqrt h)$，本征值为 $h(n+\tfrac12)$；多维取各坐标张量积并把本征值相加。下文的 $H_h$ 取这个完备基上按实本征值乘法的自伴实现，定义域由乘过本征值的系数仍平方可和来确定。令 $U_h(t)=e^{-itH_h/h}$，在该基上逐项乘单位相位。

经典流记为
$$
 R_t(q,p)=(q\cos t+p\sin t,\ p\cos t-q\sin t).
$$
第二十一章的精确 Egorov 等式在这里为
$$
 U_h(t)^*\operatorname{Op}_h^w(a)U_h(t)=\operatorname{Op}_h^w(a\circ R_t).
$$
具体地，用酉缩放 $f(x)\mapsto h^{-d/4}f(x/\sqrt h)$，把 $H_h/h$ 变为该章的无尺度振子；Weyl 符号相应以 $(q,p)\mapsto(\sqrt h\,q,\sqrt h\,p)$ 缩放。这个缩放与 $R_t$ 交换，一维等式遂给出带尺度版本。高维对各坐标的中点核分别应用一维的线性协变，给出同一个旋转作用；也可先分离测试符号再用 Schwartz 测试函数的张量稠密性延拓。

## 23.2 第一层结论：能量壳支撑

**引理 23.1（二次符号的对称乘积）。** 对 Schwartz 符号 $a$，写 $A_h=\operatorname{Op}_h^w(a)$。则在 $H_h$ 定义域内，
$$
 \frac{H_h A_h+A_h H_h}{2}
 = \operatorname{Op}_h^w\left(Pa-\frac{h^2}{8}\Delta_{q,p}a\right).
$$

**证明。** 在中点核中置 $m=(x+y)/2,r=x-y$。势能两侧对称乘法给出因子 $(|x|^2+|y|^2)/4=|m|^2/2+|r|^2/8$；将第二项在动量 Fourier 积分中分部积分，得 $-h^2\Delta_p a/8$。动能两侧的和除二对应 $-h^2(\Delta_x+\Delta_y)/4$ 作用于核（输入一侧通过分部积分）。由 $\Delta_x+\Delta_y=\tfrac12\Delta_m+2\Delta_r$，前一项给出 $-h^2\Delta_q a/8$，后一项给出 $|p|^2a/2$。这是在 Schwartz 向量上的恒等式。$A_h$ 的核是 Schwartz 核，左右乘 $H_h$ 得到的相应核也仍是 Schwartz，且有限 Hermite 组合在定义域图范数中稠密；于是同一关系在定义域上成立。

**定理 23.2（仅要求趋零的残差）。** 若 $\|u_h\|_2=1$、$u_h\in\operatorname{Dom}(H_h)$，$E_h\to E$ 且 $\|(H_h-E_h)u_h\|_2\to0$，则每个半经典测度都是总质量为一、支撑在 $\{P=E\}$ 上的概率测度。

**证明。** 由 Cauchy–Schwarz 不等式知 $\langle H_hu_h,u_h\rangle=E_h+o(1)$。有限 Hermite 组合上分部积分给出 $\||x|u_h\|_2^2+\|h\nabla u_h\|_2^2=2\langle H_hu_h,u_h\rangle$；在定义域中用有限模态和逼近时，等式应用于两个部分和的差，控制了加权及导数范数，从而也对 $u_h$ 成立。$E\ge0$，且上一章给出紧性所需的统一二阶矩界，故 $\mu$ 有总质量一。

取实值 $a\in C_c^\infty$，对称乘积和上一章的 Weyl 算子有界性给出
$$
\begin{aligned}
 \left|\left\langle\operatorname{Op}_h^w((P-E)a)u_h,u_h\right\rangle\right|
 &\le \|\operatorname{Op}_h^w(a)\|\,\|(H_h-E_h)u_h\|_2\\
 &\quad +|E_h-E|\,\|\operatorname{Op}_h^w(a)\|
       +\frac{h^2}{8}\|\operatorname{Op}_h^w(\Delta_{q,p}a)\| .
\end{aligned}
$$
右边趋零，因此 $\int(P-E)a\,d\mu=0$。若光滑测试函数的紧支集避开 $\{P=E\}$，用它除以 $P-E$ 后作 $a$ 即得其积分为零。由正性和局部光滑逼近，$\mu$ 支撑在这个壳上。

## 23.3 第二层结论：旋转不变性及一维唯一性

**定理 23.3（更小残差带来不变性）。** 保留定理 23.2 的假设，将残差加强为 $\|(H_h-E_h)u_h\|_2=o(h)$。则每个半经典测度 $\mu$ 都满足 $(R_t)_*\mu=\mu$，对所有 $t\in\mathbb R$ 成立。在 $d=1$ 时，若 $E>0$，$\mu$ 是半径 $\sqrt{2E}$ 圆上的归一化弧长；若 $E=0$，$\mu=\delta_0$。

**证明。** 在 Hermite 展开中逐项用 $|e^{-it\lambda/h}-e^{-itE_h/h}|\le |t|\,|\lambda-E_h|/h$，得到
$$
 \|U_h(t)u_h-e^{-itE_h/h}u_h\|_2
 \le \frac{|t|}{h}\|(H_h-E_h)u_h\|_2=o(1)
$$
对每个固定 $t$ 成立。用 Weyl 算子的一致范数界估计两种单位向量的二次型差，整体相位抵消。精确 Egorov 等式因而给出 $\int a\circ R_t\,d\mu=\int a\,d\mu$，对所有紧支光滑 $a$ 成立，推广到连续紧支测试得到不变性。若 $d=1,E>0$，在能量圆上对 $t\in[0,2\pi]$ 平均 $a\circ R_t$，对每个起点所得都是同一个圆平均；再与概率测度 $\mu$ 积分，便知 $\int a\,d\mu$ 就是圆平均。若 $E=0$，能量壳只有原点，不变性即使不用也能唯一确定测度。

对于任意一维归一化近似本征态列，在上述小残差假设下，所有半经典子列的极限都相同，因此 Weyl 测试沿整列收敛。对高维，从一个起点出发的旋转只绕过壳上的一条轨道，不能用上面的平均论证推出整个壳的均匀测度。

## 23.4 相邻两级的叠加显示阈值不能放松

**命题 23.4（精确读数和临界反例）。** 在一维设 $z=(q,p)$、$s=(q^2+p^2)/(2h)$、$\theta=\arg(q+ip)$。对单独本征态 $u_{n,h}$，Husimi 测度为
$$
 g_n(s)\,ds\,\frac{d\theta}{2\pi},\qquad
 g_n(s)=e^{-s}s^n/n!,\quad s\ge0 .
$$
设 $h\downarrow0$，且 $h(n+1)\to E>0$。对 $w_h=(u_{n,h}+u_{n+1,h})/\sqrt2$，取 $E_h=h(n+1)$，其残差范数恰为 $h/2$；半经典测度在能量圆上的角密度是 $(1+\cos\theta)/(2\pi)$，不是旋转不变测度。

**证明。** 对相干态配对做换元 $X=x/\sqrt h$。若 $\zeta=(q-ip)/\sqrt h$，Hermite 的 Rodrigues 公式与分部积分给出
$$
 \int_{\mathbb R}H_n(X)e^{-X^2+\zeta X}\,dX
 =\sqrt\pi\,\zeta^n e^{\zeta^2/4}.
$$
边界项由实高斯的二次衰减消失，剩余复参数高斯积分可从实参数解析延拓。用 $u_{n,h}$ 的实归一化常数得
$$
 \langle u_{n,h},\phi_z^h\rangle
 =e^{-(q^2+p^2)/(4h)+ipq/(2h)}
   \frac{(q-ip)^n}{(2h)^{n/2}\sqrt{n!}}.
$$
平方后用 $dq\,dp=h\,ds\,d\theta$ 即得单态公式。$g_n$ 的均值和方差都是 $n+1$，由两次对积分 $\int_0^\infty e^{-s}s^n\,ds=n!$ 的递推计算。于是 $hs$ 集中到 $E$：均值趋 $E$，方差 $h^2(n+1)$ 趋零；$g_{n+1}$ 也一样。

正交性给 $\|w_h\|_2=1$，两项本征值相对 $E_h$ 分别为 $-h/2,+h/2$，故残差范数确为 $h/2$。叠加后的密度相对于 $ds\,d\theta/(2\pi)$ 为
$$
 \tfrac12\bigl(g_n(s)+g_{n+1}(s)\bigr)+\cos\theta\sqrt{g_n(s)g_{n+1}(s)}.
$$
交叉项的径向因子可写成 $g_n(s)\sqrt{s/(n+1)}$。用 $|\sqrt{x}-1|\le |x-1|$ 和 Cauchy–Schwarz 不等式，它与 $g_n(s)$ 的 $L^1(ds)$ 差不超过 $(n+1)^{-1/2}$，趋零。对有界连续测试，$hs$ 集中与统一角积分把三项都送到半径 $\sqrt{2E}$ 处，于是留下所称的角密度。凭上一章定理，同一结论是 Weyl 半经典测度。若只把 $o(h)$ 改成 $O(h)$，角向偏差就可能完整地保留下来。

## 习题

<div data-mb-exercise="ch23-ex01">

**23.1　只乘位置平方。** 单独计算 $|x|^2/2$ 与 $\operatorname{Op}_h^w(a)$ 的对称乘积，说明其修正项为何只含动量变量的 Laplace 算子；给出第 $j$ 坐标的版本。

</div>

<div data-mb-exercise="ch23-ex02">

**23.2　能量展宽有多快。** 对单态 $u_{n,h}$，求 Husimi 下的 $P(q,p)$ 的均值、方差；若 $h(n+\tfrac12)\to E>0$，给出偏离本征能量超过固定 $\varepsilon>0$ 的 Chebyshev 上界。

</div>

<div data-mb-exercise="ch23-ex03">

**23.3　从圆投影到位置密度。** 在一维定理 23.3 的 $E>0$ 情形中，求 $\mu$ 的位置边缘密度，并证明实际位置分布 $|u_h(x)|^2dx$ 沿给定列也弱收敛到它。

</div>

<div data-mb-exercise="ch23-ex04">

**23.4　相对相位转动角图。** 把 $w_h$ 改成 $(u_{n,h}+e^{i\varphi}u_{n+1,h})/\sqrt2$，计算极限角密度和角向第一 Fourier 矩。说明共同相位与相对相位的区别。

</div>

<div data-mb-exercise="ch23-ex05">

**23.5　高维同能量，不同极限。** 在 $d=2$、固定极限总能量 $E>0$ 的情况下，构造两列同一精确本征值下的张量积本征态，分别给出两种不同的半经典极限。

</div>

[本章习题解答](SOLUTIONS.md#第二十三章)

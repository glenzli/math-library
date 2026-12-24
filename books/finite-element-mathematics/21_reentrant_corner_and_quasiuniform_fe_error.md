# 第二十一章　同样大小的三角形，为什么在凹角处会少掉一阶

在纸上画一个缺了右下角的方形，用等大的三角形铺满，再求零边温度的 Poisson 方程。即使热源在凹角附近正好为零，角尖的温度也可能不是一张平滑的斜面。把三角形统一缩小，靠角尖的误差确实下降，但下降的阶数不一定仍是一阶。我们沿用《偏微分方程》第十七章的角点模态，进一步把它变成有限元误差的上下界；下界尤其要说明为什么并非只有某一种插值选得不好。

## 21.1 从角点齐次函数得到一个可计算的弱解

设 $\Omega$ 为有界多边形，原点是一个内角为 $\omega\in(\pi,2\pi)$ 的顶点。在某个固定半径内，$\Omega$ 正好是扇形 $0<\theta<\omega$。取 $R>0$ 使这一描述对 $0<r<3R$ 成立，记
$$
 \alpha=\frac{\pi}{\omega},\qquad
 w(r,\theta)=r^\alpha\sin(\alpha\theta),\qquad
 u(r,\theta)=\chi(r)w(r,\theta).
$$
其中光滑截止 $\chi$ 在 $r\le R$ 为一、在 $r\ge2R$ 为零，其余区域把 $u$ 记作零。特别地，$\alpha\in(1/2,1)$，$u$ 连续且零边值。定义能量半范数
$$
 |v|_1=\left(\int_\Omega|\nabla v|^2\,dx\right)^{1/2}.
$$

**引理 21.1（供离散检验的角模态）。** $u\in H_0^1(\Omega)$，$u\notin H^2(\Omega)$，并且 $u$ 是具有 $L^2$ 右端的零边弱解 $-\Delta u=f$。在 $0<r<R$，有
$$
 |\nabla u|=\alpha r^{\alpha-1},\qquad
 |D^2u|_{\mathrm F}=\sqrt2\,\alpha(1-\alpha)r^{\alpha-2},
 \tag{21.1}
$$
且 Hessian 作为线性映射将每个方向的长度乘以 $\alpha(1-\alpha)r^{\alpha-2}$。

**证明。** 在扇形选择 $z^\alpha=r^\alpha e^{i\alpha\theta}$ 的分支，$w$ 即其虚部，因此调和。若 $g(z)=z^\alpha$，则 $\nabla w=(\operatorname{Im}g',\operatorname{Re}g')$，而
$$
 D^2 w=
 \begin{pmatrix}\operatorname{Im}g''&\operatorname{Re}g''\\
                 \operatorname{Re}g''&-\operatorname{Im}g''\end{pmatrix}.
$$
平方矩阵为 $|g''|^2I$，给出方向无关的长度倍率与 (21.1)。梯度平方在角尖的径向积分含 $r^{2\alpha-1}$，可积；Hessian 平方含 $r^{2\alpha-3}$，不积。$u$ 在其余区域光滑且零边，故由多边形上的零迹刻画，$u\in H_0^1(\Omega)$。在开域内部计算得
$$
 f=-\bigl(\chi''(r)r^\alpha+(2\alpha+1)\chi'(r)r^{\alpha-1}\bigr)
           \sin(\alpha\theta),
$$
它仅在远离角尖的变换带可能非零，因此有界且平方可积。对紧支撑光滑试验函数分部积分，再用其在 $H_0^1$ 中的稠密性，得到所述弱式。

## 21.2 准一致网格上的上界：近处和远处要分开估

令 $\mathcal T_h$ 是相容、形状规则的三角网格，$h_K$ 为单元直径，$h=\max_K h_K$。所谓**准一致**，是有只依赖网格族的正数 $c_0$，对每个 $K$ 都有 $c_0 h\le h_K\le h$。形状规则意指三角形的内切圆半径与直径的比有统一正下界。用连续分片仿射零边空间 $V_h\subset H_0^1(\Omega)$，令 $u_h\in V_h$ 为 Poisson Galerkin 解。

远离角点时，仍可使用单元节点插值 $I_K$ 的基本估计
$$
 |v-I_Kv|_{H^1(K)}\le C h_K\|D^2v\|_{L^2(K)}\qquad(v\in H^2(K)).
 \tag{21.2}
$$
在参考三角形上，先减掉一个仿射函数，使余项及其梯度各分量均值为零，再对余项和梯度分别用 Poincaré 不等式，便以 Hessian 控制余项的 $H^2$ 范数。由于二维参考三角形上的 $H^2$ 控制点值，余项的三个节点值与它们的仿射插值梯度也受同一个范数控制。最后缩放回 $K$；形状规则保证两个主尺度都与 $h_K$ 同阶，得到 (21.2)。

**定理 21.2（准一致网格的角点误差上界）。** 对充分小的 $h$，
$$
 |u-u_h|_1\le C h^\alpha .
 \tag{21.3}
$$

**证明。** 由连续弱式与离散弱式相减，$\int_\Omega\nabla(u-u_h)\cdot\nabla v_h=0$ 对每个 $v_h\in V_h$ 成立。因此 $u_h$ 以常数一实现空间里的最佳能量逼近，尤其误差不超过 $|u-I_hu|_1$，其中 $I_h$ 读入 $u$ 的节点值。

将 $r_K=\min_{\overline K}|x|<h$ 的三角形放在近处。这些 $K$ 都在半径 $2h$ 内，且面积至少是常数倍的 $h^2$，所以总数有统一上界。其节点值至多为 $C h^\alpha$，由仿射基函数梯度界可得每个 $|\nabla I_hu|\le C h^{\alpha-1}$；在这些三角形上梯度平方积分之和不超过 $C h^{2\alpha}$。$u$ 的梯度平方在半径 $2h$ 的积分也不超过 $C h^{2\alpha}$，直接用 (21.1) 即可。

其余三角形上用 (21.2) 后平方求和。由于整段都远于 $h$，得到
$$
 \sum_{r_K\ge h}|u-I_hu|_{H^1(K)}^2
 \le C h^2\left(1+\int_h^R r^{2\alpha-3}\,dr\right)
 \le C h^{2\alpha}.
$$
分开处理角尖后，整个估计从未假设 $u$ 全局属于 $H^2$。

## 21.3 一个角尖单元就能挡住更高阶

**命题 21.3（固定相似角单元的误差下界）。** 额外假设每张网格有一个角尖单元 $K_h=hK_*$，其中非退化三角形 $K_*$ 在闭扇形中并以原点为顶点，形状固定。则对充分小的 $h$，存在 $c>0$ 使
$$
 \inf_{v_h\in V_h}|u-v_h|_1\ge c h^\alpha .
 \tag{21.4}
$$
使用 $hK_*$ 只为给出简单明确的下界条件，不能用单个数值插值误差未下降的现象代替这一结论。

**证明。** 当 $h$ 小到 $K_h$ 在 $r<R$ 内时，$u(hy)=h^\alpha w(y)$，且 $\nabla u(hy)=h^{\alpha-1}\nabla w(y)$。任一 $v_h$ 对 $K_h$ 给出一个常向量梯度 $g$。换元 $x=hy$ 后，
$$
 \int_{K_h}|\nabla u-g|^2\,dx
 =h^{2\alpha}\int_{K_*}|\nabla w-h^{1-\alpha}g|^2\,dy
 \ge h^{2\alpha}\inf_{\overline g\in\mathbb R^2}
               \int_{K_*}|\nabla w-\overline g|^2\,dy.
$$
最优常向量是梯度的平均；该最小值严格正，因为 $D^2w$ 在远离原点的单元内部处处非零，故 $\nabla w$ 不是几乎处处常量。于是单个单元的误差已给出 (21.4)。

在一致缩小角尖单元的族上，(21.3) 和 (21.4) 给出同一个 $h^\alpha$。下一章减少角尖单元的尺度，再精算远处众多单元叠加后的误差，解释为什么仅让最靠里的第一层变小还不够。

## 21.4 习题

<div data-mb-exercise="ch21-ex01">

**21.1** 全局形状不变，把同一个截止形状改为 $\chi_R(r)=\chi_1(r/R)$，其中 $\chi_1=1$ 于 $r\le1$、$\chi_1=0$ 于 $r\ge2$。给出相应解能量范数及右端 $L^2$ 范数对 $R$ 的精确缩放关系。

</div>

<div data-mb-exercise="ch21-ex02">

**21.2** 证明三角形 $K$ 上最逼近梯度场 $G\in L^2(K;\mathbb R^2)$ 的常向量是 $\frac1{|K|}\int_KG$。据此求 $K_h=hK_*$ 上使平方误差最小的梯度向量，并写出关于 $h$ 的确切比例。

</div>

<div data-mb-exercise="ch21-ex03">

**21.3** 在标准 L 形域，即边长 $2$ 的正方形去掉右下的单位正方形后，对三个剩下的单位方块作 $m\times m$ 等分并按固定方向劈成三角形。给出凹角参数 $\alpha$、单元总数与 (21.3)–(21.4) 蕴含的能量误差阶。

</div>

<div data-mb-exercise="ch21-ex04">

**21.4** 写 $J(v)=\tfrac12|v|_1^2-\int_\Omega fv$。由弱方程证明 $J(u_h)-J(u)=\tfrac12|u-u_h|_1^2$。在角尖相似网格上，这一能量数值的误差阶是什么？

</div>

<div data-mb-exercise="ch21-ex05">

**21.5** 令 $\theta\downarrow0$ 而 $0<r<R$ 固定，求从扇形内部逼近第一条边时 Hessian 的四个分量极限。径向二阶导数在边上的极限为零，为什么这不表示 Hessian 也消失？

</div>

[查看习题解答](SOLUTIONS.md#第二十一章)

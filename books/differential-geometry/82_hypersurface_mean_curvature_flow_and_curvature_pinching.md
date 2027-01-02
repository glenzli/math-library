# 第八十二章　超曲面平均曲率流的第二基本形式演化与曲率夹挤

曲线缩短流中曲率满足扩散-反应方程。对高维超曲面，需要分别计算第二基本形式、形算子以及各主曲率的标量不变量。由于诱导度量随时间变化，协变张量及相应混合张量的演化方程不同。以下将得到曲率的标量演化式与相对夹挤估计。

## 82.1 协变第二基本形式与形算子的演化

设 $F_t:M^m\to\mathbb R^{m+1}$ 为双侧光滑超曲面的法向平均曲率流，采用第八十章的迹规范。取时空光滑单位法向 $n$，写

局部计算并不要求 $M$ 紧致；双侧性与给定的时空光滑单位法向保证 $H$ 的符号在各点使用一致的法向规范。对于等式 (82.7) 的全局最大原理，后文另加紧致无边界与 $H>0$ 的条件。
$$
 h_{ij}=\langle D_iF_j,n\rangle,\quad A^i{}_j=g^{ik}h_{kj},
 \quad H=\operatorname{tr}A,\quad S=\operatorname{tr}(A^2)=|h|^2 .
$$
这里 $F_i=\partial_i F$，标量 $H$ 可以为负，$\partial_tF=Hn$。根据 (80.2) 前的度量演化，有
$$
 \partial_tg_{ij}=-2H h_{ij},\qquad
 \partial_tg^{ij}=2H g^{ik}g^{j\ell}h_{k\ell} .
$$
后式来自对 $g^{ik}g_{kj}=\delta^i_j$ 求时间导数。又由 $\langle n,F_i\rangle=0$ 和 $|n|=1$ 得
$$
 \langle n_t,F_i\rangle=-\partial_i H,\qquad n_t=-dF(\nabla H).
$$

在时间固定的坐标中求 $h_{ij}$ 的时间导数。由 $D_j n=-dF(A\partial_j)$，环境的普通导数交换给
$$
 \begin{aligned}
 \partial_t h_{ij}
 &=\langle D_iD_j(Hn),n\rangle+\langle D_iF_j,n_t\rangle\\
 &=\partial_i\partial_j H-H\langle D_i n,D_j n\rangle
                                            -\Gamma^k_{ij}\partial_k H\\
 &=(\nabla^2 H)_{ij}-H(h^2)_{ij},
 \end{aligned}
 \tag{82.1}
$$
其中 $(h^2)_{ij}=h_{ik}g^{k\ell}h_{\ell j}$；第二行用 $\langle D_iD_jn,n\rangle=-\langle D_i n,D_jn\rangle$ 及 Gauss 分解 $D_iF_j=\Gamma^k_{ij}F_k+h_{ij}n$。再给 $A=g^{-1}h$ 求导，不能遗失逆度量的导数，得到

在固定坐标中 $\partial_t(g^{-1}h)=(\partial_tg^{-1})h+g^{-1}\partial_th$，其中第一项为 $2HA^2$，第二项为 $(\nabla^2H)^\sharp-HA^2$。相加即为 (82.2)，这一步不能对协变分量作不变度量下的简单抬指标。
$$
 \partial_t A=(\nabla^2 H)^\sharp+HA^2 .
 \tag{82.2}
$$
两式中二次项的符号相反，其原因在于指标提升所依赖的逆度量随时间变化。

## 82.2 Euclidean 超曲面的 Simons 恒等式

第七十章的导数交换未必要求极小。取一点的法正交标架且在那里令 $h_{ij}=\lambda_i\delta_{ij}$；由 Codazzi，$\sum_k\nabla_kh_{kj}=\nabla_j H$。因此 (70.2) 的计算在 Euclidean 环境中变为
$$
 \begin{aligned}
 (\Delta h)_{ij}
  &=(\nabla^2 H)_{ij}
      +\sum_k\big[-h(R(e_k,e_i)e_k,e_j)
                    -h(e_k,R(e_k,e_i)e_j)\big].
 \end{aligned}
$$
曲率采用第十章符号，Gauss 方程在这个标架中给 $R(e_k,e_i)e_j=\lambda_k\lambda_i(\delta_{ij}e_k-\delta_{kj}e_i)$。和式的非对角项为零，对角第 $i$ 项为

例如令 $i=j$、$k\ne i$，则 $R(e_k,e_i)e_k=-\lambda_k\lambda_i e_i$，$R(e_k,e_i)e_i=\lambda_k\lambda_i e_k$；代入两个曲率作用项分别得到 $\lambda_k\lambda_i^2$ 和 $-\lambda_k^2\lambda_i$。$k=i$ 时两项均为零。非对角项在该主标架下亦为零。
$$
 \sum_k\lambda_k\lambda_i(\lambda_i-\lambda_k)
 =H\lambda_i^2-S\lambda_i .
$$
所以通过任意一点的对角化得到张量公式
$$
 \Delta h=\nabla^2H+Hh^2-Sh.
 \tag{82.3}
$$
当 $H=0$ 时正好成为 Euclidean 极小超曲面的式 (70.2)。把 (82.3) 抬起一个指标，用固定时刻的度量相容性，和 (82.2) 消去 Hessian：
$$
 \boxed{(\partial_t-\Delta) A=SA.}
 \tag{82.4}
$$
这里的 $A$ 是固定参数域上的混合张量；粗 Laplace 算子采用各时刻的诱导联络。

## 82.3 平均曲率及第二基本形式范数的演化

混合张量取迹为其自然缩并，无须额外的度量因子。由 (82.4) 得
$$
 (\partial_t-\Delta)H=SH .
 \tag{82.5}
$$
第二个不变量为 $S=\operatorname{tr}(A^2)$。用迹的循环性、联络的乘积规则及 (82.4) 得
$$
 \begin{aligned}
 \partial_t S&=2\operatorname{tr}(A\partial_t A),\\
 \Delta S&=2\operatorname{tr}(A\Delta A)+2|\nabla A|^2,\\
 \boxed{(\partial_t-\Delta)S=2S^2-2|\nabla A|^2 .}
 \end{aligned}
 \tag{82.6}
$$
其中 $|\nabla A|^2=\sum_k\operatorname{tr}((\nabla_{e_k}A)^2)$，每个 $\nabla_{e_k}A$ 为自伴变换，故这确为非负平方范数。球面内缩的精确模型上，$H=m/r$（选向内法向），$S=m/r^2$，空间上 $\nabla A=0$。由 $r'=-m/r$ 算得 $H_t=m^2/r^3=SH$ 及 $S_t=2m^2/r^4=2S^2$，两式同时取等于纯反应项。

## 82.4 相对曲率夹挤估计

若 $M$ 紧闭且初始 $H>0$，则在给定的光滑流上 $H$ 保持严格正：先在任意紧时间段取 $C>\max S$，对 $e^{-Ct}H$ 使用第八十一章的负最小值反证，得到 $H\ge0$；继而由 (82.5) 得 $H_t-\Delta H=SH\ge0$，所以最小值不下降。可以定义
$$
 Q=\frac{S}{H^2}.
$$
设 $L=\partial_t-\Delta$。把 $L(H^{-2})=-2SH^{-2}-6H^{-4}|\nabla H|^2$ 与 (82.6) 代入乘积公式，反应项 $2S^2/H^2$ 彼此抵消：
$$
 LQ=-\frac{2|\nabla A|^2}{H^2}-\frac{6S|\nabla H|^2}{H^4}
                       +\frac4{H^3}\langle\nabla S,\nabla H\rangle .
$$
利用 $\nabla S=2\langle A,\nabla A\rangle$，逐项配成

显式展开 $\nabla Q=H^{-2}\nabla S-2SH^{-3}\nabla H$，右端漂移项即 $2H^{-3}\langle\nabla H,\nabla S\rangle-4SH^{-4}|\nabla H|^2$。平方项的交叉项为 $4H^{-3}\langle\nabla A,A\otimes dH\rangle=2H^{-3}\langle\nabla S,\nabla H\rangle$；两者相加恢复前式，且 $H^2$ 的所有反应项已消去。
$$
 \boxed{
 (\partial_t-\Delta)Q
 =\frac2H\langle\nabla H,\nabla Q\rangle
     -\frac2{H^4}|H\nabla A-A\otimes dH|^2 .
 }
 \tag{82.7}
$$
在空间最大处 $\nabla Q=0$，余项非正；用与 (80.4) 同样的时空最大值反证（先减去 $\epsilon t$）便有
$$
 \max_M Q(t)\le\max_M Q(0).
$$
该估计控制的是曲率比值，而非绝对曲率上界。例如收缩球面满足 $Q=1/m$ 恒定，但在坍缩时 $S$ 发散。

令 $q_0=\max_M Q(0)$。若 $m\ge2$ 且 $1/m\le q_0<1/(m-1)$，则不只可得正性，还能给出定量夹挤。写 $\alpha_i=\lambda_i/H$，有 $\sum_i\alpha_i=1$、$\sum_i\alpha_i^2\le q_0$。对任一 $i$，Cauchy–Schwarz 给 $q_0\ge \alpha_i^2+(1-\alpha_i)^2/(m-1)$（$m\ge2$）。解这个二次不等式得到
$$
 \frac{1-\sqrt{(m-1)(mq_0-1)}}{m}\le
 \frac{\lambda_i}{H}\le
 \frac{1+\sqrt{(m-1)(mq_0-1)}}{m}.
$$
左端严格为正；在 $q_0=1/m$ 时上下界重合为 $1/m$，在临界阈值时左端退化为零。

![三维超曲面的归一主曲率平面及临界夹挤圆](figures/82_normalized_principal_curvature_pinching.svg)

在 $m=3$ 时，令 $\alpha_i=\lambda_i/H$，平面 $\sum_i\alpha_i=1$ 内的非负主曲率组成等边三角形，且 $Q=\sum_i\alpha_i^2=1/3+\sum_i(\alpha_i-1/3)^2$。因此给定 $Q$ 的等值线是以 $(1/3,1/3,1/3)$ 为中心的圆；$Q=1/2$ 的圆恰与三条边相切于中点（临界主曲率列表）。严格夹挤 $Q<1/2$ 的区域位于三角形内部。此图说明维数三的点态代数条件，不预断言空间上每个点的曲率都能实现任意给定列表。

对 $m\ge2$，Cauchy–Schwarz 给 $Q\ge1/m$。如果某个主曲率 $\lambda_1\le0$，其余项的和为 $H-\lambda_1\ge H>0$，故
$$
 S\ge\sum_{i=2}^m\lambda_i^2
    \ge\frac{(H-\lambda_1)^2}{m-1}\ge\frac{H^2}{m-1}.
$$
因此若紧致无边界流的初始截面上处处满足 $Q<1/(m-1)$，则后一切光滑时刻仍严格满足该条件，且全部主曲率为正。非严格阈值不保证严格正性；例如圆柱 $S^{m-1}\times\mathbb R$ 的一个主曲率为零，其 $Q$ 恰为 $1/(m-1)$。奇异极限的整体形状需要其他估计，不能由上述夹挤恒等式直接确定。

## 习题

<div data-mb-exercise="ch82-ex01">

**练习 82.1。** 取向内单位法向的半径 $r(t)$ 的缩小球面，固定单位球的角坐标，直接计算 $g_{ij},h_{ij},A^i{}_j$ 及其时间导数，并核对 (82.1)、(82.2) 的二次项符号。

</div>

<div data-mb-exercise="ch82-ex02">

**练习 82.2。** 从 (82.5) 证明 $(\partial_t-\Delta)H^2=2SH^2-2|\nabla H|^2$，结合 (82.6) 写出 $|\mathring h|^2=S-H^2/m$ 的演化。若 $M$ 紧闭且初始 $\mathring h=0$ 处处成立，证明这一条件在光滑区间内保持。

</div>

<div data-mb-exercise="ch82-ex03">

**练习 82.3。** 对 (82.7) 在紧闭流上给出初始比值上界的严格最大原理证明。特别说明若梯度漂移项符号未知，为什么最大值证明不受其影响。

</div>

<div data-mb-exercise="ch82-ex04">

**练习 82.4。** 设 $m\ge2$，$H>0$。若 $Q\le1/(m-1)$，证明所有主曲率非负，并刻画存在零主曲率时的全部主曲率列表。再用 Euclidean 圆柱说明这个列表确实实现。

</div>

<div data-mb-exercise="ch82-ex05">

**练习 82.5。** 若某个空间时刻有 $S=H^2/m$ 处处成立，证明该时刻 $A=(H/m)I$。若该时刻 $M$ 连通且 $m\ge2$，由 Codazzi 推出 $H$ 为常数；若还紧闭且 $H>0$，证明其像为一个半径 $m/H$ 的完整圆球。

</div>

[查看本章题解](SOLUTIONS.md#第八十二章)

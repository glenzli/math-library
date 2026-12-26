# 第五十四章　非中心对称凸体应从哪里取极：Santaló 点的存在、唯一和极体重心判据

第五十章讨论了原点位于凸体内部时的极体与极面积，第五十一章处理了中心对称凸体的面积乘积。对于没有中心对称性的凸体，仅把原点移到任意内部点会得到不同的极面积。那么能否选出一个几何上自然、唯一、且与仿射坐标变化相容的中心？本章证明极面积对极化中心是严格凸函数，并在靠近边界时必发散，从而得到唯一的 Santaló 点；进一步建立该点与极体重心之间的精确关系。

## 54.1　将极面积视为内部中心的函数

设 $K\subset\mathbb R^2$ 是紧凸体，即非空紧凸集且内部非空。记 $u(\theta)=(\cos\theta,\sin\theta)$，支撑函数为

$$
 h_K(\theta)=\max_{x\in K}u(\theta)\cdot x .
$$

当 $z\in\operatorname{int}K$ 时，平移凸体 $K-z$ 含原点于内部，且支撑函数为

$$
 h_z(\theta)=h_K(\theta)-u(\theta)\cdot z>0.
$$

设 $P_K(z)=|(K-z)^\circ|$，即以 $z$ 为极化中心所得到的极体面积。由第五十章的极体径向函数 $\rho_{(K-z)^\circ}(\theta)=1/h_z(\theta)$，极坐标积分给

$$
 P_K(z)=\frac12\int_0^{2\pi}\frac{d\theta}{h_z(\theta)^2}.
 \tag{54.1}
$$

对内部点 $z$，取 $\epsilon>0$ 使闭球 $\overline B(z,\epsilon)\subset K$，则所有 $h_z(\theta)\ge\epsilon$。因此公式右端有限且正。此处不要求 $K$ 边界光滑：支撑函数关于 $\theta$ 连续，关于 $z$ 仿射，足以进行下面的参数微分。

## 54.2　梯度、Hessian 与严格凸性

**定理 54.1（极面积的导数）。** 函数 $P_K$ 在 $\operatorname{int}K$ 上为 $C^\infty$，且

$$
 \begin{aligned}
 \nabla P_K(z)&=\int_0^{2\pi}u(\theta)h_z(\theta)^{-3}\,d\theta,\\
 D^2P_K(z)&=3\int_0^{2\pi}
         u(\theta)u(\theta)^{\mathsf T}h_z(\theta)^{-4}\,d\theta .
 \end{aligned}
 \tag{54.2}
$$

对每个内部点，Hessian 矩阵严格正定。特别地，$P_K$ 严格凸。

**证明。** 在固定内部点 $z_0$ 附近选闭球 $\overline B(z_0,2\epsilon)\subset K$。对 $z\in B(z_0,\epsilon)$，所有方向的 $h_z$ 至少为 $\epsilon$，并且 $\partial_{z_i}h_z=-u_i$。反复关于 $z$ 微分 $h_z^{-2}$，每一项都有有限的局部一致上界（含 $\epsilon$ 的固定倒数幂及有界的 $u_i$）。于是各阶参数微分都可在积分号下进行，直接得到 (54.2)。对任意 $v\in\mathbb R^2\setminus\{0\}$，

$$
 v^{\mathsf T}D^2P_K(z)v
   =3\int_0^{2\pi}(v\cdot u(\theta))^2h_z(\theta)^{-4}\,d\theta>0.
$$

因为 $v\cdot u$ 除了两个垂直方向外非零，而 $h_z>0$。沿内部任意非退化线段的二阶导数均严格正（凸体内部是凸集），所以 $P_K$ 严格凸。证毕。

更具体地，令 $D=\operatorname{diam}K>0$，则 $h_z(\theta)\le D$，因而

$$
 D^2P_K(z)\succeq \frac{3\pi}{D^4}I_2 .
 \tag{54.3}
$$

这里矩阵不等式来自 $h_z^{-4}\ge D^{-4}$ 以及 $\int_0^{2\pi}u u^{\mathsf T}d\theta=\pi I_2$（逐项积分正弦、余弦平方及混合项）。注意直径对固定凸体是常数，(54.3) 对所有内部点成立，即便中心靠近边界时真实 Hessian 可能大得多。

## 54.3　边界发散确保极小值不会只存在于极限

严格凸性只能说明极小点至多一个，还没有说明其存在。在一个开凸域中，函数可能单调趋向边界但从未取得下确界，因此须另证极面积在边界的行为。

**引理 54.2（极面积在边界趋无穷）。** 若内部点列 $z_j$ 收敛到 $z_*\in\partial K$，则 $P_K(z_j)\to+\infty$。

**证明。** 在边界点 $z_*$ 取一个支撑单位法向 $u(\theta_*)$，即 $h_K(\theta_*)=z_*\cdot u(\theta_*)$；这是紧凸集的支撑超平面性质。令 $r_j=h_{z_j}(\theta_*)>0$，则 $r_j\to0$。因为 $z_j\in K$，每个 $K-z_j$ 中的向量长度至多 $D$。通过支撑函数的最大值定义，得方向上的一致 Lipschitz 界

$$
 |h_{z_j}(\theta)-h_{z_j}(\theta_*)|
 \le D\|u(\theta)-u(\theta_*)\|
 \le D|\theta-\theta_*|
$$

（在实数角参数上取相邻代表）。选择固定 $0<\eta<\pi$。在 $\theta_*-\eta\le\theta\le\theta_*+\eta$，有 $h_{z_j}(\theta)\le r_j+D|\theta-\theta_*|$。于是由 (54.1) 的非负积分，

$$
 \begin{aligned}
 P_K(z_j)&\ge\frac12\int_{-\eta}^{\eta}
                    \frac{dt}{(r_j+D|t|)^2}\\
 &=\frac1D\left(\frac1{r_j}-\frac1{r_j+D\eta}\right)
                  \longrightarrow+\infty.
 \end{aligned}
 \tag{54.4}
$$

这里圆周积分的局部小弧可以跨过角参数零点，因为支撑函数以 $2\pi$ 为周期。证毕。

现在取任意一个内部点 $z_0$。设 $z_j$ 是 $P_K$ 的极小化序列，可使 $P_K(z_j)\le P_K(z_0)+1$。由紧性，某子列在 $K$ 中收敛；引理54.2 排除其极限位于边界，因此落在内部。连续性随即给极小点存在，而定理54.1 给唯一性。

**定义 54.3（Santaló 点）。** 令 $s(K)$ 为 $P_K$ 在 $\operatorname{int}K$ 上唯一的极小点，即

$$
 s(K)=\arg\min_{z\in\operatorname{int}K}|(K-z)^\circ|.
 \tag{54.5}
$$

这一定义对于任意平面凸体成立，不需要先假定对称性或者边界可微。以它为中心的面积乘积称为这里的最小极面积乘积 $|K|P_K(s(K))$。关于这一乘积在所有凸体之间的普遍最优上下界，是区别于本章的进一步不等式问题。

## 54.4　极化中心最优当且仅当其极体重心为零

设 $L=(K-z)^\circ$。因为其径向函数为 $1/h_z(\theta)$，极坐标的向量一阶矩为

$$
 \int_L y\,dy
  =\int_0^{2\pi}\int_0^{h_z(\theta)^{-1}}
             r u(\theta)\,r\,dr\,d\theta
  =\frac13\int_0^{2\pi}u(\theta)h_z(\theta)^{-3}\,d\theta .
$$

若 $\operatorname{cent}(L)=|L|^{-1}\int_L y\,dy$ 为面积重心，结合 (54.2) 得

$$
 \nabla P_K(z)=3P_K(z)\operatorname{cent}((K-z)^\circ).
 \tag{54.6}
$$

**定理 54.4（Santaló 点的极重心刻画及误差下界）。** 一个内部点 $z$ 等于 $s(K)$，当且仅当 $(K-z)^\circ$ 的重心为原点。并且

$$
 P_K(z)-P_K(s(K))\ge
                \frac{3\pi}{2D^4}\|z-s(K)\|^2.
 \tag{54.7}
$$

**证明。** $s(K)$ 是开域中的极小点，所以 $\nabla P_K(s(K))=0$。另一方面，严格凸且可微的函数在凸域里的临界点必是唯一极小点：沿连接两个点的线段积分导数，初始导数为零、后续导数正，给出任何另一点处函数值更大。由 (54.6) 及 $P_K(z)>0$，临界条件正好等价于极体重心为零。

定量部分令 $s=s(K)$、$v=z-s$。对函数 $t\mapsto P_K(s+tv)$ 应用积分形式的二阶 Taylor 定理，初始一阶导数为零，(54.3) 给

$$
 P_K(z)-P_K(s)
 =\int_0^1(1-t)v^{\mathsf T}D^2P_K(s+tv)v\,dt
 \ge\frac{3\pi}{2D^4}\|v\|^2 .
$$

证毕。

还可获得一个由极体重心控制中心误差的上界。由 (54.3) 沿线段积分梯度差，

$$
 (\nabla P_K(z)-\nabla P_K(s))\cdot(z-s)
        \ge\frac{3\pi}{D^4}\|z-s\|^2.
$$

用 Cauchy–Schwarz，结合 (54.6)，得到

$$
 \|z-s(K)\|\le
       \frac{D^4}{\pi}P_K(z)\|\operatorname{cent}((K-z)^\circ)\|.
 \tag{54.8}
$$

在 $z=s(K)$ 时此式显然，其他情况除以 $\|z-s\|$ 即可。它是一个给定极化中心的有限误差证书；其中常数随凸体径向尺度变化，不能视为与尺寸无关的长度界。

## 54.5　仿射相容性与对称凸体的中心

对任意可逆线性映射 $A$ 及平移向量 $b\in\mathbb R^2$，令 $K'=AK+b$。将 $z'=Az+b$ 作为极化中心，$K'-z'=A(K-z)$。由极化的线性变换公式 $(AL)^\circ=A^{-\mathsf T}L^\circ$，面积变换给

$$
 P_{K'}(Az+b)=|\det A|^{-1}P_K(z).
 \tag{54.9}
$$

内部中心的变量映射为双射，所以由唯一极小性，

$$
 s(AK+b)=As(K)+b,\qquad
 |AK+b|P_{AK+b}(s(AK+b))=|K|P_K(s(K)).
 \tag{54.10}
$$

若 $K$ 关于 $c$ 中心对称，仿射映射 $x\mapsto2c-x$ 保持 $K$，代入 (54.10) 得 $s(K)=2c-s(K)$，即 $s(K)=c$。更一般地，保持 $K$ 的任何仿射对称都必须固定其 Santaló 点。注意这种判据不说 $s(K)$ 在所有凸体中等于原凸体重心：定理54.4 的重心属于平移后所得的极体。本书下一章将用具体多边形检验中心位置。

**小结。** 极面积是中心变量上的严格凸光滑函数，边界发散保证唯一极小值存在；极体重心为零精确刻画该中心，且中心具有仿射相容性。这使面积乘积可以对任意紧凸体在内在选定的极化中心处研究。

## 习题

<div data-mb-exercise="ch54-ex01">

证明对于单位圆盘 $B$，有 $s(B)=0$。直接使用 (54.2) 计算 $P_B(0)$、$\nabla P_B(0)$ 和 $D^2P_B(0)$。

</div>

<div data-mb-exercise="ch54-ex02">

对 $K=AB+b$，其中 $A$ 可逆且 $B$ 为单位圆盘，求 Santaló 点与极小面积乘积。使用 (54.9) 区分极面积和面积乘积。

</div>

<div data-mb-exercise="ch54-ex03">

复核 (54.4) 的下界：若 $D=2$、$r_j=1/j$、$\eta=1/2$，将其化成关于 $j$ 的表达式，并计算该下界除以 $j$ 的极限。

</div>

<div data-mb-exercise="ch54-ex04">

假设给定凸体直径 $D=3$，内部点 $z$ 的极面积比最小极面积大不超过 $\pi/54$。使用 (54.7) 求 $\|z-s(K)\|$ 的上界，不假定凸体对称。

</div>

<div data-mb-exercise="ch54-ex05">

设平面紧凸体 $K$ 关于直线 $x=2$ 镜像对称。证明 $s(K)$ 位于这条直线上。解释单靠此对称为何不一定能确定其纵坐标。

</div>

# 第九十章　一个曲率张量第一次失去非负性时，可以选择哪个方向来比较

上一章验证了三维 Ricci 张量的零特征值方向上的反应项非负。然而，特征向量不是事先固定的标量函数，随时间变化的度量也会改变单位球面。要把那个点态代数事实用于偏微分方程，最直接的办法不是试图对最小特征值到处求导，而是在它第一次可能变成负值的时间，把相应的零方向延拓成局部向量场，并对张量作用在该向量场上的标量函数应用极值论证。

## 90.1 第一次零特征值所在的标量试验

设 $M$ 非空紧闭，$g(t)$ 为光滑度量族，$U(t)$ 为对称协变二阶张量族。令 $U>0$ 表示它作为二次型严格正定，$U\ge0$ 表示半正定。若初时 $U>0$，后续某点不再正定，则在一个包含该时刻的紧时间段内可以取第一次失去严格正定性的时间 $t_*>0$。这是因为相对于当前 $g(t)$ 的最小特征值在紧参数域上连续，初时有严格正的统一下界。此时 $U(t_*)\ge0$ 处处成立，并存在点 $x_*$ 和单位向量 $v$ 使 $U(v,v)=0$。由半正定性得到 $U(v,\cdot)=0$，例如对任意 $w$ 考虑 $U(v+sw,v+sw)\ge0$ 的一次项。

把 $v$ 延拓成在点 $(x_*,t_*)$ 满足 $\nabla v=0$ 的局部光滑向量场 $V$，可以在该时刻的空间法坐标中取常系数，再光滑延伸到邻近时间。定义标量 $u(x,t)=U(V,V)$。在 $(x_*,t_*)$ 处，时间左导数非正且空间 Laplace 非负，因为它在该时刻为零、同一空间邻域内非负，并在此前非负。另一方面，由乘积公式，
$$
 (\partial_t-\Delta)u
     =((\partial_t-\Delta)U)(v,v)
 \quad\text{在 }(x_*,t_*) .
 \tag{90.1}
$$
所有含 $\partial_tV$ 或 $\Delta V$ 的额外项都由 $U(v,\cdot)=0$ 消掉，而空间一阶交叉项由 $\nabla V=0$ 消掉。所以若对任意潜在的第一次零方向都有 $((\partial_t-\Delta)U)(v,v)>0$，便与标量的极值不等式矛盾，进而保有 $U>0$。这就是下文实际使用的张量最大值论证；不需要预先把最小特征值当作光滑函数。

## 90.2 三维 Ricci 非负性的保持

取 $n=3$，$g(t)$ 为已有的紧闭 Ricci 流，记 $P=\operatorname{Ric}$、$R=\operatorname{tr}P$，约定如第八十九章。目标是：若初始 $P\ge0$，则在共同光滑区间内始终 $P\ge0$。

固定任意已有光滑的紧时间段 $[0,T]$。取 $\delta(t)=\epsilon e^{Ct}>0$，$\epsilon$ 足够小使全段 $\delta\le1$，并定义
$$
 U=P+\delta g.
$$
初始 $U>0$。若有第一次零方向，取 $g$ 正交标架把 $U$ 对角化为 $(0,b,c)$，其中 $b,c\ge0$。则 $P$ 特征值为 $(-\delta,b-\delta,c-\delta)$。由 (89.3) 和 $\partial_tg=-2P$，
$$
 (\partial_t-\Delta)U=2\mathcal C_g(P)-2P^2+\delta'g-2\delta P .
$$
在零方向 $v=e_1$ 上，$P^2(v,v)=\delta^2$、$P(v,v)=-\delta$，所以最后两个二次项恰相消，留下
$$
 ((\partial_t-\Delta)U)(v,v)=2\mathcal C_g(P)_{11}+C\delta .
$$
使用三维关系 (89.7)，这一点 $K_{12}=(b-c-\delta)/2$、$K_{13}=(c-b-\delta)/2$。因此
$$
 2\mathcal C_g(P)_{11}
    =(b-c-\delta)(b-\delta)+(c-b-\delta)(c-\delta)
    =(b-c)^2-\delta(b+c)+2\delta^2.
$$
由于当前紧时间段上 $P$ 的范数有统一有限界，而且 $\delta\le1$，可以选与 $\epsilon$ 无关的 $C$ 严格大于所有可能的 $b+c$ 上界，然后才令 $\epsilon\le e^{-CT}$。由此
$$
 ((\partial_t-\Delta)U)(v,v)\ge(C-b-c)\delta>0.
$$
第 90.1 节排除首次零方向，所以 $P+\epsilon e^{Ct}g>0$。对固定时间令 $\epsilon\downarrow0$，得到 $P\ge0$。由于紧区间任意选择，结论适用于整个已有的光滑区间。

## 90.3 严格正的最小 Ricci 特征值还有定量比较

若初始有 $P\ge p_0g$，其中 $p_0>0$，定义 $y(t)=p_0/(1-2p_0t)$；只在 $t<1/(2p_0)$ 且流存在的紧时间段进行估计。我们证明
$$
 P(t)\ge y(t)g(t).
 \tag{90.2}
$$
取 $U=P-(y-\delta)g$，仍令 $\delta=\epsilon e^{Ct}$，小到 $r=y-\delta>0$。初始严格正定。首次零方向上，$P$ 的三个特征值为 $(r,b,c)$，$b,c\ge r$。由 (89.3) 和度量时间导数，
$$
 ((\partial_t-\Delta)U)(v,v)
          =2\mathcal C_g(P)_{11}-y'+\delta',
$$
因为 $-2P^2+2rP$ 在该方向相消。此时 (89.7) 给
$$
 2\mathcal C_g(P)_{11}
       =(r+b-c)b+(r+c-b)c=r(b+c)+(b-c)^2\ge2r^2.
$$
再代 $y'=2y^2$，得到首次零方向的导数至少为
$$
 2(y-\delta)^2-2y^2+C\delta
             =(C-4y)\delta+2\delta^2>0
$$
只要选 $C>4\max_{[0,T]}y$。故由 (90.1) 与 $\epsilon\downarrow0$ 得 (90.2)。它表明如果整个流真的光滑延伸至 $t=1/(2p_0)$，最小 Ricci 特征值的下界发散，将与终时光滑性冲突。这个上界与第三维球面模型相容：初始截面曲率 $\kappa>0$ 时 $p_0=2\kappa$，Einstein 缩放时间为 $1/(4\kappa)$。

## 90.4 比起标量曲率的正比例下界也会保持

现在令 $0\le\alpha<1/3$，假设初始 $P\ge\alpha Rg$。取迹可知初始 $R\ge0$，并且 (86.6) 在光滑流上保持 $R\ge0$。要证明夹逼
$$
 \boxed{P(t)\ge\alpha R(t)g(t)}
 \tag{90.3}
$$
对所有已有光滑时刻成立，先计算纯代数边界。若在一个三维曲率数据的 Ricci 主标架中 $\lambda_1=\alpha R$、$\lambda_2=b,\lambda_3=c$，则 $b+c=(1-\alpha)R$。用 (89.7) 和 $S=|P|^2$ 得到
$$
 \begin{aligned}
 2\mathcal C_g(P)_{11}-2\alpha S
  &=\alpha R(b+c)+(b-c)^2
           -2\alpha\big(\alpha^2R^2+b^2+c^2\big)\\
  &=\alpha^2(1-3\alpha)R^2+(1-\alpha)(b-c)^2\ge0.
 \end{aligned}
 \tag{90.4}
$$
最后一行只用 $2(b^2+c^2)=(b+c)^2+(b-c)^2$。

取 $U=P-\alpha Rg+\delta g$。在首次零方向，$\lambda_1=\alpha R-\delta$，由 (86.2)、(89.3) 给
$$
 ((\partial_t-\Delta)U)(v,v)=2\mathcal C_g(P)_{11}-2\alpha S+\delta',
 \tag{90.5}
$$
因为 $-2P^2+2(\alpha R-\delta)P$ 在该方向为零。要将 (90.4) 用于这个移位后的数据，给全部三个 Ricci 特征值同时增加 $\delta/(1-3\alpha)$，得到 $\widetilde\lambda_i$ 和 $\widetilde R=\sum_i\widetilde\lambda_i$。零方向现在恰满足 $\widetilde\lambda_1=\alpha\widetilde R$。

需要注意，$\mathcal C_g(P)_{11}$ 在三维由三个 Ricci 特征值的二次多项式确定，具体为 $\big((\lambda_1+\lambda_2-\lambda_3)\lambda_2+(\lambda_1+\lambda_3-\lambda_2)\lambda_3\big)/2$。因此 $F(\lambda)=2\mathcal C_g(P)_{11}-2\alpha S$ 也是三变量二次多项式。只在代数上评价 $F(\widetilde\lambda)$，不宣称它对应某个新的光滑流；由 (90.4)，$F(\widetilde\lambda)\ge0$。在任意固定紧时间段，原特征值有一致界。令 $0<\delta\le1-3\alpha$，使移位幅度至多一；于是多项式的一阶导数在一个包含这些线段的紧盒内有一致界，故存在与 $\epsilon$ 无关的常数 $D$ 使 $F(\lambda)\ge-D\delta$。选 $C>D$，再令 $\epsilon$ 足够小确保 $\delta=\epsilon e^{Ct}\le1-3\alpha$，(90.5) 即严格大于零。由 (90.1) 排除首次零方向，令 $\epsilon\downarrow0$，证明 (90.3)。

这些估计可控制 Ricci 特征值之间的比例，但并未证明三维 Ricci 流一定趋向恒曲率。在维数三，若初始 $R\ge0$ 且 $P=(R/3)g$，可对所有 $\alpha<1/3$ 适用 (90.3)，最后令 $\alpha\uparrow1/3$，由迹零推出此等号在后续光滑时间保持。

## 习题

<div data-mb-exercise="ch90-ex01">

**练习 90.1。** 在第 90.1 节的首次零方向上，逐项写出标量 $U(V,V)$ 的 Laplace 乘积公式，解释为何即使 $\Delta V\ne0$，仍能得到 (90.1)。

</div>

<div data-mb-exercise="ch90-ex02">

**练习 90.2。** 若三维度量初始 $P\ge p_0g$、$p_0>0$，由 (90.2) 证明对应紧闭流的体积满足 $V(t)\le V(0)(1-2p_0t)^{3/2}$。与 (86.7) 在 $R_0=3p_0$ 时作比较。

</div>

<div data-mb-exercise="ch90-ex03">

**练习 90.3。** 对缩放的三维积模型 $S^2(r(t))\times S^1(L)$（$r^2(t)=r_0^2-2t$，$L$ 固定），求 Ricci 算子特征值，并解释为什么 (90.2) 不能把初始半正定改成任意统一的严格正下界。

</div>

<div data-mb-exercise="ch90-ex04">

**练习 90.4。** 在 $\lambda_1=\alpha R$ 的三维点态数据上重新配方得到 (90.4)，并在 $0<\alpha<1/3, R>0$ 时证明这一纯代数边界反应严格为正。为什么严格正的反应项不能直接意味着一个固定的更大的 $\alpha$ 在任意早期时刻都适用？

</div>

<div data-mb-exercise="ch90-ex05">

**练习 90.5。** 若初始 $P\ge\alpha Rg$ 且 $R>0$（$0<\alpha<1/3$），由 (90.3) 给出各个 Ricci 特征值以及最大值与最小值之比的一致界。给出一组与这些点态代数界相容但比值不为一的特征值列表，解释为何单凭界不能推出比值趋向一。

</div>

[查看本章题解](SOLUTIONS.md#第九十章)

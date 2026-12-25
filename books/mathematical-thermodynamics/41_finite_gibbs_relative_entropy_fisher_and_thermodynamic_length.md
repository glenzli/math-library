# 第四十一章　把两个温度的平衡态放在一起，能否用熵给它们之间的差异定量

第三十七至四十章通过能级和振动模态求热容曲线。温度改变时，Boltzmann 权重会发生变化：热容大的温度区间，粒子在不同能级之间的占据概率更容易重新分配。本章从有限能级的 Gibbs 平衡族出发，求两个平衡态之间的相对熵、温度参数的统计信息度量与对应的热力学长度。该长度不是状态变量的欧氏距离，而是随平衡能量波动改变尺度的路径长度；它将用于下一章比较有限次与热库接触的总熵代价。

## 41.1　有限 Gibbs 概率族和能量涨落

令有限个微观状态编号 $i=1,\ldots,m$，能量 $E_i\in\mathbb R$，取 Boltzmann 常数 $k_B=1$ 的单位。能级简并可以用同一个能量重复编号表示。定义反温度参数 $\beta=1/T$（实际正温度为 $\beta>0$，数学上的有限状态公式允许所有实 $\beta$）及
$$
 Z(\beta)=\sum_i e^{-\beta E_i},\qquad
 \psi(\beta)=\log Z(\beta),\qquad
 p_\beta(i)=\frac{e^{-\beta E_i}}{Z(\beta)}.
 \tag{41.1}
$$
所有权重严格正，故 $\psi$ 和概率族光滑。记平均能量 $U(\beta)=\sum_i E_i p_\beta(i)$、能量方差 $V(\beta)=\sum_i(E_i-U(\beta))^2p_\beta(i)$。直接对有限和求导，
$$
 \psi'(\beta)=-U(\beta),\quad
 \partial_\beta p_\beta(i)=p_\beta(i)[U(\beta)-E_i],\quad
 \psi''(\beta)=V(\beta)=-U'(\beta).
 \tag{41.2}
$$
若并非所有 $E_i$ 相等，方差对任意有限反温度严格为正，$\psi$ 严格凸、$U$ 严格递减。在正温度坐标中热容 $C(T)=dU/dT=\beta^2V(\beta)$（无量纲熵单位）。

## 41.2　相对熵恰为对数配分函数的凸性差

定义离散概率的相对熵
$D(p\mid q)=\sum_i p(i)\log(p(i)/q(i))$
（这里所有 $q(i)>0$），它一般不对称。凸性给非负性：$D(p\mid q)=\sum_i q(i)\phi(p(i)/q(i))$，其中 $\phi(s)=s\log s$ 严格凸且均值一，故仅在 $p=q$ 时为零。

**定理 41.1（Gibbs 相对熵与 Bregman 差）。** 对任意有限反温度 $\beta,\alpha$，
$$
 D(p_\beta\mid p_\alpha)=\psi(\alpha)-\psi(\beta)
                     -\psi'(\beta)(\alpha-\beta).
 \tag{41.3}
$$
特别地，对 $h=\alpha-\beta$，
$$
 D(p_\beta\mid p_{\beta+h})
 =h^2\int_0^1(1-s)V(\beta+sh)\,ds .
 \tag{41.4}
$$
对任意紧反温度区间，两端都落在该区间时，$D(p_\beta\mid p_{\beta+h})=\frac12 V(\beta)h^2+O(|h|^3)$ 一致成立。

**证明。** 由 (41.1)，
$\log p_\beta(i)-\log p_\alpha(i)=(\alpha-\beta)E_i+\psi(\alpha)-\psi(\beta)$。
以 $p_\beta$ 加权求和，再用 $\psi'(\beta)=-U(\beta)$，得到 (41.3)。对光滑 $\psi$ 作带积分余项的二阶 Taylor 展开就是 (41.4)；紧区间上 $V'$ 一致有界，故余项为 $O(|h|^3)$。证毕。

因此当能量不全相等时，$D(p_\beta\mid p_\alpha)=0$ 当且仅当 $\beta=\alpha$。另一种对称比较由两式相加得到
$$
 D(p_\beta\mid p_\alpha)+D(p_\alpha\mid p_\beta)
       =(\alpha-\beta)(U(\beta)-U(\alpha)).
 \tag{41.5}
$$
它沿正向及反向比较的总和由两温度间的平均能量变化量决定，而单向相对熵依赖比较的顺序。

## 41.3　Fisher 度量与热力学长度

一个已知来自 $p_\beta$ 的状态 $i$，对参数 $\beta$ 的对数似然导数为 $\partial_\beta\log p_\beta(i)=U(\beta)-E_i$，期望为零，其平方的期望即 Fisher 信息
$$
 g(\beta)=\sum_i p_\beta(i)(\partial_\beta\log p_\beta(i))^2=V(\beta).
 \tag{41.6}
$$
这也从微小相对熵 (41.4) 的二次项读出。对有序的两个端点 $\beta_0<\beta_1$，定义这一条 Gibbs 平衡曲线段上的热力学长度
$$
 \mathcal L(\beta_0,\beta_1)=\int_{\beta_0}^{\beta_1}\sqrt{V(s)}\,ds.
 \tag{41.7}
$$
对反向路径取对应绝对长度；一般连续分段 $C^1$ 参数路径 $\beta(t)$ 的长度为 $\int\sqrt{V(\beta(t))}|\dot\beta(t)|dt$。因此往返路径会增加长度，即使端点完全相同。这一定义是平衡概率族内的路径长度，而非相对熵本身，也不等同于任意动力学系统的耗散度量。

若用温度 $T>0$ 表达，同一长度微元因为 $d\beta=-dT/T^2$、$V=C/\beta^2$，写作
$$
 ds=\sqrt{V(\beta)}\,|d\beta|
     =\frac{\sqrt{C(T)}}{T}|dT|.
 \tag{41.8}
$$
这是同一参数曲线重参数化后的长度，不依赖输入使用 $T$ 还是 $\beta$。

**命题 41.2（概率平方根的普通球面长度）。** 令
$v(\beta)=(\sqrt{p_\beta(1)},\ldots,\sqrt{p_\beta(m)})$，则 $\|v(\beta)\|=1$，且
$$
 4\,\|v'(\beta)\|^2=V(\beta).
 \tag{41.9}
$$
故 $\mathcal L$ 是概率平方根曲线在单位球面上的弧长的两倍。特别地，
$$
 \mathcal L(\beta_0,\beta_1)
 \ge2\arccos\!\left(\sum_i\sqrt{p_{\beta_0}(i)p_{\beta_1}(i)}\right).
 \tag{41.10}
$$

**证明。** 由概率归一性，平方根向量范数一；逐坐标求导得 $v_i'=(U-E_i)\sqrt{p_\beta(i)}/2$，求平方和即 (41.9)。单位球面任意分段光滑曲线的长度不小于端点夹角：可固定起点单位向量 $v_0$，对 $\arccos(v_0\cdot v)$ 微分，其绝对导数由 Cauchy 不等式及 $v'\perp v$ 控制在 $\|v'\|$ 内，端点处按连续性取极限；积分即得距离下界。乘二得到 (41.10)。证毕。

当概率曲线不是球面最短弧时不必等号成立。该下界只比较平衡族限定路径与概率平方根球面允许的一般路径。

## 41.4　两个能级可将长度精确积分

**例题 41.3。** 两种能级 $0$、$\Delta>0$，分别在 $g_0,g_1$ 个微观状态中重复出现（$g_0,g_1$ 正整数）。令经过总计的激发概率为
$$
 r(\beta)=\frac{g_1e^{-\beta\Delta}}{g_0+g_1e^{-\beta\Delta}}.
$$
则 $U=\Delta r$、$V=\Delta^2r(1-r)$，且 $r'=-\Delta r(1-r)$。当 $\beta$ 从 $\beta_0$ 增至 $\beta_1$，$r$ 减小，换元给
$$
 \mathcal L(\beta_0,\beta_1)
 =\int_{r(\beta_1)}^{r(\beta_0)}\frac{dr}{\sqrt{r(1-r)}}
 =2\left[\arcsin\sqrt{r(\beta_0)}
           -\arcsin\sqrt{r(\beta_1)}\right].
 \tag{41.11}
$$
这次 (41.10) 是等号：平方根向量由两个固定的正交单位向量（分别为两组能级的均匀平方根方向）线性组合，系数为 $\sqrt{1-r},\sqrt r$，故实际就在一个球面大圆短弧上移动。

从有限正反温度 $\beta_0$ 冷却至 $\beta\to+\infty$，$r\to0$，长度趋向有限值 $2\arcsin\sqrt{r(\beta_0)}$。这里的有限长度不表示可以用有限真实时间达到绝对零度；定义只涉及一族平衡概率和参数曲线，并没有给出达到平衡需要多少时间。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 证明将所有能量平移同一常数 $E_i\mapsto E_i+c$，Gibbs 概率、能量方差、相对熵及热力学长度均不变，并指出平均能量怎样改变。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 若将所有能量乘以 $a>0$，令新反温度区间为 $[\beta_0/a,\beta_1/a]$，证明新平衡族在对应端点的概率与原族相同，长度也相同。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 对给定紧反温度区间，若能量不全相同，证明存在 $0<v_-\le v_+<\infty$ 使任意两端点有 $v_-(\alpha-\beta)^2/2\le D(p_\beta\mid p_\alpha)\le v_+(\alpha-\beta)^2/2$。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 在例题41.3取 $g_0=g_1=1$，求从 $\beta=0$ 到 $\beta\to+\infty$ 的平衡路径长度，以及从 $\beta\to-\infty$ 至 $\beta\to+\infty$ 的总长（负反温度在此仅为数学有限状态族的一部分）。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 对均匀的两个状态，能量分别 $0,\Delta$，取 $\beta=0,\alpha=\log3/\Delta$。求两个平衡态、两方向相对熵以及它们之和，并核对 (41.5) 的右侧。

</div>

# 第十五章　停下激励以后，哪种余振始终不会消失

给琴板加阻尼，再停止激励，能量确实不再增加。但这只说明每一时刻没有从阻尼里拿到能量，不能说明所有振动终将被它耗掉。决定余振是否消失的，不是阻尼矩阵有几个零，而是能否有一条保守振动轨道始终留在这些零方向中。即使这样的轨道刚刚被弱耦合破坏，衰减速度也可能非常慢。

## 15.1 先把零耗散与真正的无耗子空间拆开

沿用第十四章的有限维模型，关掉输入 $u$。对 $K$ 的每个特征值 $\kappa>0$，记其整个特征空间为 $E_\kappa=\ker(K-\kappa I)$。定义
$$
\mathcal N=\bigoplus_{\kappa\in\operatorname{spec}(K)}(E_\kappa\cap\ker C).
\tag{15.1}
$$
这是由同时为保守本征向量且不受阻尼的方向张成的空间。$\ker C$ 上某一瞬间的速度不耗能，不意味着之后仍留在那里：要看 $K$ 怎样改变加速度。

**定理 15.1（全部余振指数消失的判据）。** 存在常数 $M\ge1,\alpha>0$，使所有无输入的初值满足
$$
E(t)\le M e^{-2\alpha t}E(0)\qquad(t\ge0)
\tag{15.2}
$$
当且仅当 $\mathcal N=\{0\}$。一般情形下，$q$ 和 $\dot q$ 在 $\mathcal N^\perp$ 上的分量指数衰减；总能量的极限恰等于初态投影到 $\mathcal N$ 的能量。

**证明。** $K$ 保持 $\mathcal N$，又因对称而保持其正交补；$C$ 在 $\mathcal N$ 上为零，因对称也保持其正交补。因此两部分的齐次方程彼此独立，能量相加。在 $\mathcal N$ 上，方程化成保守振荡，各本征空间频率为 $\sqrt\kappa$，故有非零能量就不会指数衰减。

在正交补上，把位移和速度叠成一阶状态，系统矩阵为
$$
L=\begin{pmatrix}0&I\\-K&-C\end{pmatrix}
$$
（此处的 $K,C$ 是限制到正交补后的矩阵）。若 $s$ 是其特征值，非零位移分量 $z$ 满足 $(s^2 I+sC+K)z=0$；反过来，任何满足该式的 $z\ne0$ 给一阶特征向量 $(z,sz)^\top$。第十四章的右半平面正实部计算排除 $\operatorname{Re}s>0$，$K>0$ 排除 $s=0$；若 $s$ 是非零纯虚数，命题 14.3（负频时取共轭）说明 $z$ 必在某个 $E_\kappa\cap\ker C$，和限制在正交补矛盾。所以这里所有特征值的实部严格为负。若谱离虚轴至少为 $\beta>0$，Jordan 块演化只有 $t^j e^{st}$ 型项，对任意 $0<\alpha<\beta$ 都可由常数乘 $e^{-\alpha t}$ 控制。能量是状态的一个正定二次型，故得到指数衰减和能量极限。

若 $C=D^\top D$，这个判据等价于 $D$ 在每个 $E_\kappa$ 上单射。举例说，只在一个方向测到并耗散速度，至多能单射地覆盖一维本征空间；某组固有频率若重了两次，某个组合一定留在零耗散方向。反过来，阻尼矩阵秩很小不表示存在不衰减模态：只要各个本征空间都没有留下核方向，小秩阻尼也可以让系统完全衰减。

## 15.2 弱耦合消掉了无耗振型，却只带来二阶衰减

考虑两个归一化自由度，固定 $\omega_b,\omega_d,\gamma>0$，取
$$
K=\begin{pmatrix}\omega_b^2 & \varepsilon\\
                  \varepsilon&\omega_d^2\end{pmatrix},
\qquad C=\begin{pmatrix}\gamma&0\\0&0\end{pmatrix}.
\tag{15.3}
$$
当 $|\varepsilon|<\omega_b\omega_d$ 时，$K>0$。当 $\varepsilon=0$，第二个坐标是完全无耗的独立振荡；当 $\varepsilon\ne0$，$\ker C$ 的基向量不再是 $K$ 的特征向量，由定理 15.1，最终所有能量都会衰减。下面量出原先无耗的那一对谱根离开虚轴的速度。令 $\Delta=\omega_b^2-\omega_d^2$。

**命题 15.2（近虚轴的根）。** 对固定的 $\omega_b,\omega_d,\gamma$，靠近 $i\omega_d$ 的谱根满足
$$
s_+(\varepsilon)
=i\omega_d+\frac{\varepsilon^2}{2i\omega_d(\Delta+i\gamma\omega_d)}
+O(\varepsilon^4),
\qquad
\operatorname{Re}s_+(\varepsilon)
=-\frac{\gamma\varepsilon^2}{2(\Delta^2+\gamma^2\omega_d^2)}
+O(\varepsilon^4).
\tag{15.4}
$$
另一根是其复共轭。误差估计针对上述三个参数固定不变的极限。

**证明。** 取行列式可得
$$
F(s,\eta)=(s^2+\gamma s+\omega_b^2)(s^2+\omega_d^2)-\eta,\qquad \eta=\varepsilon^2.
$$
在 $s_0=i\omega_d,\eta=0$，第一因子是 $\Delta+i\gamma\omega_d\ne0$，第二因子为零，所以
$$
\partial_sF(s_0,0)=2i\omega_d(\Delta+i\gamma\omega_d)\ne0 .
$$
简单根的隐函数定理给出一条在 $\eta=0$ 附近解析的根分支，且 $ds/d\eta=-\partial_\eta F/\partial_sF=1/\partial_sF$。代入一阶 Taylor 展开，把 $\eta$ 换回 $\varepsilon^2$，再取实部，即得 (15.4)。行列式系数全实，故负频附近由共轭得到另一根。

在这支根上，第一行方程给 $z_b=-\varepsilon z_d/(s_+^2+\gamma s_++\omega_b^2)$，分母趋向 $\Delta+i\gamma\omega_d\ne0$。于是阻尼坐标的速度幅值相对第二个坐标只有 $O(|\varepsilon|)$，而阻尼耗散按它的平方算，这就是式中二次小量的来源。公式说明 $\mathcal N=\{0\}$ 只负责判定单个系统是否衰减，并不给任意弱耦合的一族系统一个统一的正衰减指数。也不能先把 $\gamma$ 送到零、再套用以上误差界；特别在 $\Delta=0$ 时，隐函数导数的分母随 $\gamma$ 变小，两个极限需要重新分开分析。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 令 $K=\operatorname{diag}(1,1,4)$、$C=\operatorname{diag}(1,0,2)$。求 $\mathcal N$，并写出任一初态的极限能量，说明只知道总阻尼大于零为何不够。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 设 $C=\gamma uu^\top$，$u=(1,1)^\top/\sqrt2$，$\gamma>0$。分别在 $K=\operatorname{diag}(1,4)$ 和 $K=I$ 时判断是否全部指数衰减。指出改变的是哪个本征空间上的单射性。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 在 (15.3) 取 $\omega_b=2,\omega_d=1,\gamma=1$。求靠近 $i$ 的谱根在 $\varepsilon^2$ 阶的复系数，并解释该系数的实部与虚部分别度量什么。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 保持 $\omega_b,\omega_d$ 固定，且 $\Delta\ne0$。对 (15.4) 的实部二阶系数，求使其绝对值最大的 $\gamma>0$。这里优化的是固定阻尼下弱耦合渐近系数，不是有限耦合时的整条扫频曲线。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 对固定 $\omega_b,\omega_d,\gamma>0$ 和 $\varepsilon\ne0$，在一条复谱根对应的模式上计算 Hermitian 能量随时间的比例。利用这个比例说明：不存在对所有充分小非零 $\varepsilon$ 都适用的正速率 $\alpha$，哪怕 (15.2) 的前置常数允许随 $\varepsilon$ 改变。

</div>

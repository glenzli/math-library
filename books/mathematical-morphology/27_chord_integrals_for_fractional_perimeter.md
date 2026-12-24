# 第二十七章　沿弦计算分数周长

通常的周长只记住边界的长度。若让形状内的每一点与所有外部点发生随距离衰减的相互作用，就得到一种非局部周长。距离指数快到临界时，短距离贡献越来越强，重新读出普通周长；指数趋近另一端时，远距离贡献重新读出面积。对平面凸体，这两端的常数可在同一条弦积分恒等式中算清。

## 27.1 一对内外点换成一次平移

沿用[第二十六章](26_isotropic_chord_sampling_and_distance_moments.md)的参数 $d\Lambda=ds\,d\theta$，$K\subset\mathbb R^2$ 是有内点的紧凸体，$A$ 为面积、$P$ 为周长，$L$ 为弦长。对 $0<\sigma<1$，定义
$$
P_\sigma(K)=\int_K\int_{\mathbb R^2\setminus K}
                   |x-y|^{-2-\sigma}\,dy\,dx.
\tag{27.1}
$$
内点 $x$ 与外点 $y$ 的这种一向配对只计一次；换成全空间上 $|\mathbf1_K(x)-\mathbf1_K(y)|$ 的对称积分时，需要乘 $1/2$。

**命题 27.1（平移缺量公式）。** 令 $g_K(z)=|K\cap(K+z)|$，则
$$
P_\sigma(K)=\int_{\mathbb R^2}\bigl(A-g_K(z)\bigr)|z|^{-2-\sigma}\,dz .
\tag{27.2}
$$
这一恒等式对任何有限面积可测集也成立，允许积分为无穷大。

**证明。** 在（27.1）中令 $y=x+z$，使用 Tonelli 将 $x$ 积分放在对 $z$ 的积分里面。在 $\{x\in K\}$ 中排除 $x+z$ 仍在 $K$ 的部分，剩余面积是 $A-|K\cap(K-z)|$。重叠函数为偶函数（同时平移交集不改面积），故得到（27.2）。非负积分不需要事先验证有限。

## 27.2 分数阶恰好对应小于一的弦矩

**定理 27.2（分数周长的弦公式）。** 对上述平面凸体和 $0<\sigma<1$，有
$$
P_\sigma(K)=\frac{2}{\sigma(1-\sigma)}\int L^{1-\sigma}\,d\Lambda .
\tag{27.3}
$$
右侧有限，且任何倍率 $\lambda>0$ 满足 $P_\sigma(\lambda K)=\lambda^{2-\sigma}P_\sigma(K)$。

**证明。** 固定 $\theta,s$ 时，非退化截面是区间。若沿 $u_\theta$ 平移长度 $r>0$，该区间损失的重叠长度是 $L-(L-r)_+=\min(r,L)$，故
$$
A-g_K(ru_\theta)=\int_{\mathbb R}\min(r,L(\theta,s))\,ds.
$$
在（27.2）中用 $z=ru_\theta$ 的极坐标，面积元贡献一个 $r$，两对称半圆方向给同一个重叠缺量，所以采用 $[0,\pi)$ 的方向规范时加倍。然后对固定弦做径向积分：
$$
\int_0^\infty \frac{\min(r,L)}{r^{1+\sigma}}\,dr
=\int_0^L r^{-\sigma}dr+L\int_L^\infty r^{-1-\sigma}dr
=\frac{L^{1-\sigma}}{\sigma(1-\sigma)}
$$
（$L=0$ 时直接取零）。Tonelli 允许先对 $r$ 积分，得到（27.3）。所有正长度弦集中在测度 $P$ 的直线域，且 $L$ 受直径控制，所以该式有限。放大 $\lambda$ 倍会把弦长乘 $\lambda$，并在直线测度的偏移坐标中再乘一个 $\lambda$，因而得到齐次次数 $2-\sigma$。

第二十六章的点对公式只在 $p>1$ 计算内点与内点之间的距离矩；这里靠内外配对得到了 $p=1-\sigma$。二者不是直接对幂次作代换就能互相得到的同一个积分。

**推论 27.3（两端极限及几何夹逼）。** 令 $D_K$ 为 $K$ 的直径，则
$$
\begin{aligned}
\lim_{\sigma\uparrow1}(1-\sigma)P_\sigma(K)&=2P,\\
\lim_{\sigma\downarrow0}\sigma P_\sigma(K)&=2\pi A,\\
\frac{2\pi A D_K^{-\sigma}}{\sigma(1-\sigma)}
\le P_\sigma(K)&\le
\frac{2P}{\sigma(1-\sigma)}
       \left(\frac{\pi A}{P}\right)^{1-\sigma}.
\end{aligned}
\tag{27.4}
$$

**证明。** 对每条正长度弦，$\sigma\uparrow1$ 时 $L^{1-\sigma}\to1$，$\sigma\downarrow0$ 时 $L^{1-\sigma}\to L$。在测度有限的命中直线域上，统一用 $\max(1,D_K)$ 支配；未命中直线不参与积分。故由（26.1）分别得到两个端点常数。第一条不把所有直线的零弦当作零次幂；它只在命中域上数直线。

对夹逼下界，$0<L\le D_K$ 给 $L^{1-\sigma}=L L^{-\sigma}\ge L D_K^{-\sigma}$，积分后用 $\int L\,d\Lambda=\pi A$。上界在直线律下由 $x\mapsto x^{1-\sigma}$ 的凹性及 Jensen 不等式得到，再将直线律乘回质量 $P$。这两个界只用 $A,P,D_K$，不表示它们对某个具体形状同时达到。

关于非局部周长及更一般的极限，参见 [Ludwig 的原始论文](https://dmg.tuwien.ac.at/ludwig/fracperimeter.pdf)；上述常数来自本章的单向积分和半圆直线测度规范。

## 27.3 有间隙时，为什么不能只数截面的总长

**命题 27.4（远隔两块的相互作用）。** 设 $U,V$ 为有限面积可测集，彼此正距离分离，并且 $P_\sigma(U),P_\sigma(V)$ 有限。则
$$
P_\sigma(U\cup V)=P_\sigma(U)+P_\sigma(V)
             -2\int_U\int_V |x-y|^{-2-\sigma}\,dy\,dx .
\tag{27.5}
$$

**证明。** 在计算 $P_\sigma(U)$ 时，原来的外部含整块 $V$，但 $V$ 在并集模型中属于内部，必须删去这部分配对。计算 $P_\sigma(V)$ 时同理删去反向配对；对称核使两部分相同。正距离分离使所删的交互积分有限，因此分拆后可直接相减，得到（27.5）。

（27.2）仍适用于这些非凸并集，问题出在把重叠缺量简化为 $\min(r,L)$：同一直线的截面可能是“两段中间留空”，平移后一段会与另一段重叠。知道这条线上的总长度，不能重建这种相遇在什么距离发生。分数周长因而不仅反映几何大小，也能反映分离的两块之间的距离。

## 习题

<div data-mb-exercise="ch27-ex01">

将（27.1）改写成全空间中 $|\mathbf1_K(x)-\mathbf1_K(y)|$ 的对称双积分，核对系数。再从双积分直接验证放大倍率的幂次，与弦积分的推导对照。

</div>

<div data-mb-exercise="ch27-ex02">

对半径 $R$ 的圆片写出 $P_\sigma$ 的 Beta 函数公式，其中 $B(a,b)=\int_0^1 u^{a-1}(1-u)^{b-1}\,du$。用公式本身核对两个端点常数。

</div>

<div data-mb-exercise="ch27-ex03">

两块有界正面积图形 $U,V$ 的最小间距是 $d>0$，最大点对距离是 $D$。若各自分数周长有限，给出 $P_\sigma(U)+P_\sigma(V)-P_\sigma(U\cup V)$ 的上下界。若只将一块平移到无限远，差额怎样变化？

</div>

<div data-mb-exercise="ch27-ex04">

证明对圆片而言，（27.4）的 Jensen 上界与直径下界都严格不等号。相切线或直径所在的直线如何影响取等？

</div>

<div data-mb-exercise="ch27-ex05">

在实线上将分数周长定义为 $\int_I\int_{\mathbb R\setminus I}|x-y|^{-1-\sigma}\,dy\,dx$。若 $I$ 是长度为 $L$ 的区间，直接求该积分，并解释它与（27.3）的平面弦分解为何正好相容。

</div>

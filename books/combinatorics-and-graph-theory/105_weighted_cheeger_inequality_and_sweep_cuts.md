# 第一百零五章　Cheeger 不等式：从加权图的第二特征向量读出一个割

两块内部各自连得很密的图，只用一条边连接，随机游走很容易在一块里逗留。反过来，若从任何小块出发都有比例不低的边权通向外面，能否排除一个变化缓慢的非常数方向？[第九十九章](99_regular_graph_expander_mixing_and_edge_discrepancy.md)从规则图的谱估计导出了边扩张的一侧界。本章给出一般加权图的双向关系。困难的一半是：特征向量是实函数，而割只接受一个顶点子集。需要找出一条合适的高度线，而不是任意把正负坐标分成两块。

## 105.1 权重、体积和变分谱隙

取有限集合 $V$，$|V|\ge2$，给所有 $x,y\in V$ 指定对称非负实权重 $c_{xy}=c_{yx}$。假设由 $x\ne y$ 且 $c_{xy}>0$ 给出的无向边组成连通图。允许 $c_{xx}>0$，在顶点权
$$
 d_x=\sum_{y\in V}c_{xy}
$$
中对角项只计一次；它是原地停留的权重，不穿过任何割。连通性保证每个 $d_x>0$。记 $\operatorname{vol}(S)=\sum_{x\in S}d_x$、$W=\operatorname{vol}(V)$，并记
$$
 c(S,S^c)=\sum_{x\in S,\ y\in S^c}c_{xy}.
$$
横跨割的边在这个式子中只数一次。图的**导通率**为
$$
 h=\min_{0<\operatorname{vol}(S)\le W/2}
             \frac{c(S,S^c)}{\operatorname{vol}(S)} .
 \tag{105.1}
$$
至少一个单点的体积不超过 $W/2$，所以候选集非空，最小值取到。任何候选集是非空真子集，连通性给出 $c(S,S^c)>0$；而全部从 $S$ 出发的权重为 $\operatorname{vol}(S)$，故 $0<h\le1$。加权图中，点数相同的两块未必具有相同体积。对规则图，体积才与点数成正比。

令 $P$ 在实函数 $f:V\to\mathbb R$ 上作用为
$$
 (Pf)(x)=\sum_{y\in V}\frac{c_{xy}}{d_x}f(y),\qquad L=I-P .
$$
使用内积 $\langle f,g\rangle_d=\sum_x d_x f(x)g(x)$，记 $\|f\|_d^2=\langle f,f\rangle_d$；由 $c_{xy}$ 对称，$P$ 和 $L$ 均自伴。展开并交换 $x,y$ 得
$$
 \langle f,Lg\rangle_d
  =\frac12\sum_{x,y}c_{xy}(f(x)-f(y))(g(x)-g(y)).
$$
特别地，能量 $\mathcal E(f)=\langle f,Lf\rangle_d$ 非负，等于无序非对角边上的 $c_{xy}(f(x)-f(y))^2$ 之和。能量为零当且仅当 $f$ 在正权边上处处相等，由连通性等价于 $f$ 常值。由有限维实自伴谱定理，$L$ 的第二小特征值 $\gamma>0$ 满足
$$
 \gamma=\min_{f\ \text{非常数}}
       \frac{\mathcal E(f)}{\sum_xd_x(f(x)-\bar f)^2},
 \qquad
 \bar f=\frac1W\sum_xd_x f(x).
 \tag{105.2}
$$
这里从 $f$ 中减去 $\bar f$ 不改变能量，且使 $f-\bar f$ 与常数正交；在这个正交补的特征基上，商是特征值的加权平均，最小值由第二特征向量取得。等价地，$\gamma=1-\lambda_2(P)$，其中 $\lambda_2(P)$ 是按数值降序的第二特征值，不是按绝对值取最大者。

## 105.2 一侧只需指示函数，另一侧必须扫过高度

**定理（加权图的 Cheeger 不等式）。** 对上述有限连通加权图，
$$
 \frac{h^2}{2}\le\gamma\le 2h.
 \tag{105.3}
$$
更具体地，对任一非零的 $\gamma$-特征向量，适当选取符号后，扫描其正坐标的阈值即可得到一个体积不超过 $W/2$、割比至多 $\sqrt{2\gamma}$ 的非空集合。

**证明。** 给定式 (105.1) 的候选集 $S$，令 $s=\operatorname{vol}(S)$。能量 $\mathcal E(\mathbf1_S)$ 只收到跨割边的贡献，等于 $c(S,S^c)$。加权均值为 $s/W$，故分母为 $s(1-s/W)$。将这一函数代入式 (105.2) 并选一个达到 $h$ 的 $S$，得到
$$
 \gamma\le \frac{c(S,S^c)}{s(1-s/W)}
 \le 2\,\frac{c(S,S^c)}s=2h.
$$

为证另一侧，取 $Lf=\gamma f$ 且 $f\ne0$。自伴性和 $L\mathbf1=0$ 给出 $\sum_xd_xf(x)=0$，所以 $f$ 同时有正、负坐标。正支撑与负支撑不交，至少一个体积不超过 $W/2$。改变符号使正支撑较小或等于半体积，令 $g(x)=\max(f(x),0)$。对任意实数 $a,b$，$a\mapsto\max(a,0)$ 单调且为 $1$-Lipschitz，故
$$
 (a-b)(a_+-b_+)\ge(a_+-b_+)^2.
$$
对边求和应用上式，得到
$$
 \mathcal E(g)
 \le \langle g,Lf\rangle_d
 =\gamma\sum_x d_xg(x)f(x)
 =\gamma\sum_xd_xg(x)^2 .
 \tag{105.4}
$$
不能仅由 $\mathcal E(g)\le \mathcal E(f)$ 得到这一商界，因为截去负值也会缩小分母。这里用特征方程控制的是截断后的分母。

对 $t\ge0$ 置 $S_t=\{x:g(x)^2>t\}$。每个非空 $S_t$ 都在正支撑内。一个顶点被阈值扫到的总区间长度是 $g(x)^2$；一条边恰在阈值位于端点的两种平方高度之间时跨割。因此
$$
 \int_0^\infty\operatorname{vol}(S_t)\,dt=\sum_xd_xg(x)^2,\qquad
 \int_0^\infty c(S_t,S_t^c)\,dt
      =\sum_{\{x,y\}}c_{xy}|g(x)^2-g(y)^2|.
 \tag{105.5}
$$
右侧的求和均只计无序非对角边。两条等式是有限和中的区间长度恒等式；超过最大高度以后没有贡献。对边应用 Cauchy–Schwarz，
$$
 \begin{aligned}
 \sum_{\{x,y\}} c_{xy}|g(x)^2-g(y)^2|
 &\le \sqrt{\mathcal E(g)\,
                   \sum_{\{x,y\}} c_{xy}(g(x)+g(y))^2}\\
 &\le \sqrt{2\mathcal E(g)\sum_x d_xg(x)^2}.
 \end{aligned}
$$
第二步先用 $(a+b)^2\le2(a^2+b^2)$，随后用每点非对角权重之和不超过 $d_x$。由式 (105.4)，两项积分之比至多为 $\sqrt{2\gamma}$。

阈值之间只有有限个不同的 $S_t$。积分之比是这些非空集合的割比，以该集合维持的区间长度乘体积为权的加权平均，且分母严格正。一项至多等于平均，所以选取其中最小割比就给出所述集合。$t\mapsto\sqrt t$ 严格递增，按 $g$ 的值扫描与按 $g^2$ 扫描得到同一批集合；等值顶点一起进入，不需要任选顺序打破并列。由定义又有 $h\le\sqrt{2\gamma}$，证毕。

## 105.3 圈上的割为什么只测到一阶尺度

对无权 $n$-圈 $C_n$，$n\ge3$，每点的权为 $2$。任意非空真子集沿圈至少有两次从内到外或从外到内的切换，故割边至少两条；取一段连续的 $\lfloor n/2\rfloor$ 个顶点则只有两条。于是
$$
 h(C_n)=\frac1{\lfloor n/2\rfloor}.
$$
给顶点用模 $n$ 的 $j$ 编号；复指数函数 $u_k(j)=e^{2\pi i kj/n}$，$0\le k<n$，满足
$$
 (Pu_k)(j)=\tfrac12(u_k(j-1)+u_k(j+1))
          =\cos(2\pi k/n)u_k(j).
$$
不同 $k$ 的指数函数由有限几何和正交，构成复空间的基；这些实特征值也是实算子的全部谱值。因此 $\gamma(C_n)=1-\cos(2\pi/n)$。随着 $n$ 增大，由 $1-\cos u=2\sin^2(u/2)$ 和 $\sin u/u\to1$，
$$
 \frac{\gamma(C_n)}{h(C_n)^2}\longrightarrow\frac{\pi^2}{2}.
$$
所以若想把式 (105.3) 中的下界统一提高为一个正的常数乘 $h$，圈图就给出反例。二次尺度不是证明写松了才出现的。然而，对一张具体图，也许直接知道许多顶点之间如何沿边连通；[下一章](106_canonical_paths_and_spectral_gap_comparison.md)解释如何用这些路径估计变分谱隙，不必先找出最小割比。

## 习题

<div data-mb-exercise="ch105-ex01">

两点间的无向边权为 $2$，两点的对角权分别为 $1$ 和 $4$。计算 $h$、$P$ 和 $\gamma$，指出导通率的候选集有哪些。

</div>

<div data-mb-exercise="ch105-ex02">

四点无权路径按顺序编号 $1,2,3,4$。验证 $f=(2,1,-1,-2)$ 是 $P$ 的特征向量并给出其特征值。求由 $f_+^2$ 扫出的非空集合及割比，再证明扫描找到的最小割比就是全图的 $h$。

</div>

<div data-mb-exercise="ch105-ex03">

给每点增加恰好 $d_x$ 的对角权，其他边权不变。说明式 (105.1) 的候选集、$h$、$P$、$L$ 和 $\gamma$ 各如何变化。

</div>

<div data-mb-exercise="ch105-ex04">

证明不借助第二特征向量也能得到 $\mathcal E(f)\ge (h^2/2)\sum_xd_x(f(x)-\bar f)^2$。提示：选加权中位数 $m$，使得 $f>m$ 和 $f<m$ 各占至多一半体积，然后分别处理 $(f-m)_+$ 与 $(m-f)_+$。

</div>

<div data-mb-exercise="ch105-ex05">

设此图没有对角权，且非空两部 $A,B$ 之间有正权边、两部内部没有正权边。证明 $P$ 在常数的正交补上有特征值 $-1$ 而 $h>0$，说明为什么不能把式 (105.3) 的 $\gamma$ 换成 $1-\max_{\lambda\ne1}|\lambda(P)|$。

</div>

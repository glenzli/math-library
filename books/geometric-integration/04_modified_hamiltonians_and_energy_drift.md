# 第四章　有限阶修正 Hamilton 量与长时能量误差

同一只无摩擦摆用速度 Verlet 算很久，能量往往在最初的数值附近来回波动，而没有像前向 Euler 那样一路涨上去。说「因为它是辛的」还少了一步：辛性说的是相邻轨道之间的几何关系，能量却是单条轨道上的一个数。可以反过来问，能否稍微改动原来的运动方程，让这个数值步看起来是改后方程走出的精确一步？若能做到，即使只匹配到有限阶，改后方程的守恒量也能帮助估计真能量漂移。需要分清的是：近似守恒可以持续很久，数值点却未必还跟得上原轨道的相位。

## 4.1 有限阶修正 Hamilton 系统

沿用第 3.4 节的正则坐标 $(q,p)$ 和矩阵 $J$，在相空间 $\mathbb R^{2m}$ 上取
$$
H(q,p)=T(p)+V(q),\qquad
T(p)=\frac12 p^{\mathsf T}M^{-1}p,
\tag{4.1}
$$
其中 $M$ 是实对称正定矩阵，$V$ 光滑，记 $v=M^{-1}p$、$g(q)=\nabla V(q)$。保持步长 $h$ 固定，数值更新 $S_h$ 是式（3.4）的速度 Verlet。下面的余项均在事先给定的状态紧集上一致；只在相关流存在的时间内使用它们。

**定义 4.1（有限阶修正 Hamilton 量）。** 给定一步法 $\Psi_h$ 及整数 $r\ge1$，若一族光滑函数 $K_h$ 满足：对每个紧集和充分小的 $|h|$，其 Hamilton 向量场 $X_{K_h}$ 的时间 $h$ 流与 $\Psi_h$ 的差为 $O(|h|^{r+1})$，就称 $K_h$ 在此意义下匹配数值步到 $r$ 阶。取时间 $h$ 流时，参数 $h$ 在函数 $K_h$ 中已经固定，并不随着流的时间参数变化。

这里追求的是有限个泰勒系数吻合。不预设能把无限多个修正项加成一个收敛函数，更不预设该流恰好等于原数值步。对一般 $V$，先求到第一个非零修正项，就能回答比固定时间收敛更长的问题。

## 4.2 交换子与修正 Hamilton 项

仍记 $\mathcal D_{X_H}f=Df\,X_H$。对光滑函数 $F,G$，规定 Poisson 括号的顺序为
$$
\{F,G\}=(\nabla F)^{\mathsf T}J\nabla G,\qquad
\mathcal D_{X_H}f=\{f,H\}.
$$
记 $[P,Q]=PQ-QP$ 为算子交换子。按定义 3.3 的向量场 Lie 括号，
$$
[X_F,X_G]
=J D^2G\,J\nabla F-J D^2F\,J\nabla G
=X_{\{G,F\}},
\tag{4.2}
$$
因为对 $\nabla G^{\mathsf T}J\nabla F$ 求梯度，会得到 $D^2G J\nabla F-D^2F J\nabla G$。于是
$[\mathcal D_{X_F},\mathcal D_{X_G}]=\mathcal D_{X_{\{G,F\}}}$。
注意式（4.2）右边的括号顺序与左边相反，这是沿用第 3 章约定并将 Hamilton 函数放在 $\{f,H\}$ 的第二项造成的。

**定理 4.2（速度 Verlet 的四阶流匹配）。** 假定（4.1），令
$$
H_2(q,p)=
\frac1{12}v^{\mathsf T}D^2V(q)v
-\frac1{24}g(q)^{\mathsf T}M^{-1}g(q),
\qquad
\widetilde H_h=H+h^2H_2.
\tag{4.3}
$$
则 $\widetilde H_h$ 在定义 4.1 的意义下匹配 $S_h$ 到四阶；即在每个固定紧集上，
$$
S_h(z)-\phi_{X_{\widetilde H_h}}^h(z)=O(|h|^5).
\tag{4.4}
$$

**证明。** 写 $\mathsf a=\mathcal D_{X_V}$、$\mathsf b=\mathcal D_{X_T}$、$\mathsf c=\mathsf a+\mathsf b$。用第 3.2 节的拉回泰勒规则计算 $P_h f=f\circ S_h$。形式上把它记成
$$
P_h=I+h\mathsf c+\tfrac12 h^2\mathsf c^2+h^3P_3+h^4P_4+O(|h|^5).
$$
这里及以下的算子等式只比较有限个泰勒系数：先在任意光滑测试函数上应用时间导数，再对坐标函数取紧集上一致的泰勒余项。三阶系数的纯项 $\mathsf a^3,\mathsf b^3$ 与 $\mathsf c^3/6$ 一样；其他非交换单词的系数如下：
$$
\begin{array}{c|rrrrrr}
\text{单词}&\mathsf a^2\mathsf b&\mathsf a\mathsf b\mathsf a&\mathsf b\mathsf a^2&
\mathsf a\mathsf b^2&\mathsf b\mathsf a\mathsf b&\mathsf b^2\mathsf a\\ \hline
P_3&1/8&1/4&1/8&1/4&0&1/4\\
\mathsf c^3/6&1/6&1/6&1/6&1/6&1/6&1/6
\end{array}
$$
例如 $\mathsf a^2\mathsf b$ 只能来自第一个半步的二次项与中段的一次项，因而系数为 $1/8$；$\mathsf b\mathsf a\mathsf b$ 不能出现，因为中段只有一个 $\mathsf b$ 块。展开两个嵌套交换子，可把差写成
$$
\mathsf e=P_3-\mathsf c^3/6
=-\tfrac1{24}[\mathsf a,[\mathsf a,\mathsf b]]
 +\tfrac1{12}[\mathsf b,[\mathsf b,\mathsf a]].
\tag{4.5}
$$
第 3.2 节的精确对称性给出 $P_{-h}P_h=I$。比较四次项可得
$$
2P_4-\mathsf cP_3-P_3\mathsf c+\tfrac14\mathsf c^4=0,
\quad\text{即}\quad
P_4=\tfrac1{24}\mathsf c^4+\tfrac12(\mathsf c\mathsf e+\mathsf e\mathsf c).
$$
另一方面，把 $\mathsf c+h^2\mathsf e$ 用作一个固定的流导数算子，走时间 $h$。在时间泰勒公式中代入这个算子：一次项额外贡献 $h^3\mathsf e$，二次项额外贡献 $h^4(\mathsf c\mathsf e+\mathsf e\mathsf c)/2$，三次和四次项中含 $\mathsf e$ 的部分都超过四阶。故两个拉回的系数至四阶全部一致。

最后从（4.2）算出 $\mathsf e$ 的 Hamilton 函数。第一个嵌套交换子对应 $\{\{T,V\},V\}$，第二个对应 $\{\{V,T\},T\}$。由 $\{T,V\}=-v^{\mathsf T}g$，分别微分得
$$
\{\{T,V\},V\}=g^{\mathsf T}M^{-1}g,\qquad
\{\{V,T\},T\}=v^{\mathsf T}D^2V\,v.
$$
因此 $\mathsf e=\mathcal D_{X_{H_2}}$，$\mathsf c+h^2\mathsf e=\mathcal D_{X_{\widetilde H_h}}$。上述有限阶泰勒确实用于所需的精确流：修正向量场在状态和固定参数 $h$ 上一起光滑，对紧集可统一取小时间，时间五阶余项的界可不依赖 $h$。对各坐标函数应用系数比较即得（4.4）。

**例题 4.3（四次势能，一步抵消什么？）。** 取 $m=1,M=1,V(q)=q^4/4$，从 $(q,p)=(1,0)$ 出发。计算真能量在第一步的首个变化项，并用（4.3）观察该项怎样被抵消。

**解。** 式（3.4）给出
$$
q_1=1-h^2/2,\qquad
p_1=-\tfrac h2(1+q_1^3)=-h+\tfrac34 h^3+O(h^5).
$$
动能变化为 $h^2/2-3h^4/4+O(h^6)$，势能变化为 $-h^2/2+3h^4/8+O(h^6)$，所以 $H(q_1,p_1)-H(1,0)=-3h^4/8+O(h^6)$。式（4.3）在这里是 $H_2=q^2p^2/4-q^6/24$。其第一项增加 $h^2/4+O(h^4)$，第二项增加 $h^2/8+O(h^4)$。乘以 $h^2$，恰好抵消真能量变化的 $h^4$ 项。这个初值下修正能量单步变化是 $O(h^6)$；定理在任意紧集上保证的是数值流匹配到 $O(|h|^5)$，并不由这个特殊初值提高一般阶数。

## 4.3 长时间能量误差上界

**推论 4.4（留在紧集时的能量上界）。** 给定紧集 $K\subset\mathbb R^{2m}$。取充分小的固定正步长 $h$，令 $z_j=S_h^j(z_0)$。只要 $z_0,\dots,z_n$ 均在 $K$ 中，就有
$$
|H(z_n)-H(z_0)|
\le 2h^2\sup_{z\in K}|H_2(z)|+C_K n h^5.
\tag{4.6}
$$
特别地，对任意预先固定的 $c>0$，若满足 $nh\le c h^{-2}$ 和上述紧集条件，真能量变化为 $O(h^2)$。

**证明。** $\widetilde H_h$ 沿自己的精确流守恒，因为
$\nabla\widetilde H_h^{\mathsf T}J\nabla\widetilde H_h=0$。令 $\widehat z=\phi_{X_{\widetilde H_h}}^h(z)$。由（4.4），$\|S_h(z)-\widehat z\|\le c_K h^5$，且在充分小的步长下，这两点及它们之间的线段都在 $K$ 的一个固定紧邻域内。$\nabla\widetilde H_h$ 在这个邻域上一致有界。由中值估计，
$$
|\widetilde H_h(S_h(z))-\widetilde H_h(z)|
=|\widetilde H_h(S_h(z))-\widetilde H_h(\widehat z)|
\le C_K h^5.
$$
逐步相加，再从两端各移除 $h^2H_2$，得到（4.6）。若 $nh\le c h^{-2}$，则 $nh^5=(nh)h^4\le c h^2$。

**推论 4.5（增长势能给出所需的紧集）。** 再假设 $V(q)\to+\infty$ 当 $\|q\|\to\infty$。固定 $z_0$、$c>0$，则当 $h>0$ 足够小时，对所有 $nh\le c h^{-2}$，有 $|H(z_n)-H(z_0)|\le C h^2$，不必另加轨道留在紧集的假设。

**证明。** 由 $V$ 的增长与连续性，它有有限下界；正定动能和增长势能使 $H$ 的所有有限下水平集紧。设
$K=\{H\le H(z_0)+1\}$、$K'=\{H\le H(z_0)+2\}$。小步长时一步从 $K$ 出发必到 $K'$，因为 $S_h(z)\to z$ 在 $K$ 上一致，且 $H$ 在 $K$ 的紧邻域中一致连续。假若在指定时间之前的第 $j$ 步首次离开 $K$，那么第 $0$ 到第 $j$ 步都留在 $K'$。以 $K'$ 用（4.6）得到
$$
H(z_j)-H(z_0)\le (2\sup_{K'}|H_2|+c C_{K'})h^2<1
$$
（再取小 $h$），与离开 $K$ 矛盾。因此在所说的时间范围内都留在 $K$，再用（4.6）得结论。

固定步长至关重要：相邻步若用不同的 $h$，要相加的就不是同一个 $\widetilde H_h$ 的变化。即使所有步长都固定，推论也只证明这种时间尺度上的原能量接近，不保证相位接近，更不是一般光滑系统的任意长时间结论。

## 4.4 线性振子的精确修正流

取 $m=1,M=1,V(q)=\omega^2q^2/2$，$\omega>0$，此处 $p=\dot q$。第二章的计算说明，当 $0<|\omega h|<2$ 时，
$$
r_h=\sqrt{1-\omega^2h^2/4},\qquad
\theta_h=2\arcsin(\omega h/2)
$$
给出伸缩坐标 $(\omega r_h q,p)$ 中的单步转角 $\theta_h$。候选二次量
$G_h=\tfrac12(p^2+\omega^2 r_h^2 q^2)$ 的等值线正好是数值椭圆，但它产生的转动角速度为 $\omega r_h$，一般还不是所需的 $\theta_h/h$。因此要将 $G_h$ 乘以一个常数：

**命题 4.6（振子速度 Verlet 的精确修正流）。** 对 $0<|\omega h|<2$，定义
$$
\widehat H_h=\frac{\theta_h}{h\omega r_h}\,G_h,\qquad
\widehat H_0=H.
\tag{4.7}
$$
则 $\phi_{X_{\widehat H_h}}^h=S_h$，并且 $\widehat H_h=H+h^2H_2+O(h^4)$，余项在状态紧集上一致。

**证明。** 对 $G_h$，Hamilton 方程是 $\dot q=p,\ \dot p=-\omega^2 r_h^2 q$。令 $x=\omega r_h q,\ y=p$，得 $\dot x=\omega r_h y,\ \dot y=-\omega r_h x$，即第二章约定的顺时针正向转动。乘以（4.7）的系数后，时间 $h$ 恰转过 $\theta_h$，与数值矩阵同一；$h=0$ 时两者都是恒等步。令 $s=\omega h$。由第二章的展开与 $r_h^{-1}=1+s^2/8+O(s^4)$，
$$
\frac{\theta_h}{h\omega r_h}=1+\frac{s^2}{6}+O(s^4),\qquad
\frac{\theta_h r_h}{h\omega}=1-\frac{s^2}{12}+O(s^4).
$$
因此（4.7）的 $h^2$ 项是 $\omega^2 p^2/12-\omega^4 q^2/24$，与式（4.3）相同。

这给出振子的精确修正流，是因为伸缩之后可以直接读取整个线性更新及其转角。一般解析势能里的修正项会随展开阶数迅速增长。它们仍能把每一步的缺损压得极小，但要让截断的位置随步长改变。

## 4.5 解析邻域与随步长变化的截断

第 4.3 节将单步缺损沿同一个修正量相加。要延长时间区间，可以继续加入修正项。问题在于当阶数也随 $h$ 变化时，固定阶的 $O$ 估计已经无法控制余项。解析性提供两条额外信息：有统一半径可取 Cauchy 估计，而且可以同时控制数值步和截断流在复步长下的大小。

**定理 4.7（解析速度 Verlet 的截断与能量界）。** 沿用（4.1），固定非空紧凸集 $K\subset\mathbb R^{2m}$，假设 $V$ 在 $K$ 的构形投影的一个固定复邻域上有全纯延拓。存在 $a,\gamma,C,h_*>0$，它们依赖于该系统与邻域。对 $0<h<h_*$，取 $N=\lfloor a/(2h)\rfloor$。存在定义于 $K$ 的实开邻域的一族实值修正 Hamilton 函数 $H_{h,N}$，满足
$$
\sup_{z\in K}|H_{h,N}(z)-H(z)|\le C h^2,\qquad
\sup_{z\in K}\|S_h(z)-\phi_{X_{H_{h,N}}}^h(z)\|\le C h\,e^{-\gamma/h}.
\tag{4.8}
$$
若固定步长的轨道 $z_j=S_h^j(z_0)$ 给定到第 $n$ 步，且 $z_0,\ldots,z_n\in K$，则
$$
|H(z_n)-H(z_0)|\le C h^2+C(nh)e^{-\gamma/h}.
\tag{4.9}
$$
特别地，若数值点在所考察区间留在 $K$ 中，则在 $nh\le e^{\gamma/(2h)}$ 上有 $O(h^2)$ 的原能量界。

**证明。** 记 $K_\rho=\{z\in\mathbb C^{2m}:\operatorname{dist}(z,K)<\rho\}$，选 $r>0$ 使全纯延拓定义在 $\overline{K_{3r}}$ 的开邻域。速度 Verlet 是两次动量剪切夹一次位置剪切。将剪切公式用到复坐标，从 $K_{2r}$ 起步且复数 $h$ 足够小时，每个子步都留在 $K_{3r}$ 中。因此一步映射在 $(h,z)$ 中全纯，且有统一界 $\|S_h(z)-z\|\le L|h|$。这里取 $L>0$ 足够大，使 $r/(2L)$ 落在上述复步长范围内。

先在形式级数中构造修正向量场。记 $P_h u=u\circ S_h$、$\Delta=P_h-I$，则 $\Delta=O(h)$，故
$$
\mathcal L_h=\sum_{k\ge1}\frac{(-1)^{k+1}}{k}\Delta^k
$$
的每个系数都是有限和。它是一个导子。为看清这一点，把 $\sum_{k\ge0}\binom{s}{k}\Delta^k$ 记为 $P^s$。$s$ 为非负整数时，$P^s=P_h^s$，保持函数乘积及正则 Poisson 括号，因为每一个剪切都是辛映射。两种保持等式的各阶系数都是 $s$ 的多项式，在所有非负整数处成立，因而恒成立。分别在 $s=0$ 求导，得到 $\mathcal L_h$ 对乘积及括号的 Leibniz 法则。

将 $\mathcal L_h$ 作用于坐标列向量 $z$，写作 $\mathcal L_h z=h\sum_{j\ge0}h^j F_j(z)$。在每个点将光滑函数的增量写成坐标增量的线性组合，乘积法则给出 $\mathcal L_h u=h\sum_{j\ge0}h^j Du\,F_j$，所以这些系数确为向量场。对坐标列的 Poisson 括号应用导子法则，得 $DF_j J+J(DF_j)^{\mathsf T}=0$，亦即 $D(-JF_j)$ 对称。$K_r$ 为凸集，固定一点 $z_*\in K$，对 $j\ge1$ 可令
$$
G_j(z)=\int_0^1 \bigl(-JF_j(z_*+t(z-z_*))\bigr)^{\mathsf T}(z-z_*)\,dt.
$$
沿任意方向微分，并用 $D(-JF_j)$ 的对称性将被积微分写成 $t(-JF_j(z_*+t(z-z_*)))$ 的 $t$ 导数，即得 $\nabla G_j=-JF_j$。因此 $F_j=X_{G_j}$，且 $G_j(z_*)=0$。一致性给出 $F_0=X_H$。由 $P_{-h}=P_h^{-1}$，形式对数满足 $\mathcal L_{-h}=-\mathcal L_h$，故 $F_1=0$。对称流匹配的第一个非零修正正是（4.3）的 $H_2$，差一个归一化常数。

现在估计各系数。给定整数 $m_0\ge2$，取复步长圆周 $|h|=\rho_{m_0}=r/(2 Lm_0)$。从任一点 $z\in K_r$ 出发，至多 $m_0$ 次合成的总位移不超过 $m_0 L|h|=r/2$，所以这些点都在 $K_{2r}$ 内。对 $1\le k\le m_0$，
$$
\Delta^k z=\sum_{i=0}^k(-1)^{k-i}\binom{k}{i}(S_h^i(z)-z),
\qquad
\|\Delta^k z\|\le 2^k m_0 L|h|.
$$
在圆周上应用 Cauchy 系数估计，取 $\mathcal L_h z$ 中 $h^{m_0}$ 的系数，得
$$
\|F_{m_0-1}(z)\|
\le m_0 2^{m_0+1} L\,\rho_{m_0}^{-(m_0-1)}.
$$
用 $m_0 2^{m_0+1}\le 16^{m_0-1}$ 和 $m_0\le 2(m_0-1)$，可取 $B=64L/r$，使 $\sup_{K_r}\|F_j\|\le L(Bj)^j$ 对所有 $j\ge1$ 成立。$F_0$ 在 $K_r$ 上也由 $L$ 控制。

截断向量场及其 Hamilton 函数取为
$$
F_{h,N}=\sum_{j=0}^{N-1}h^jF_j,\qquad
H_{h,N}=H+\sum_{j=2}^{N-1}h^jG_j .
$$
先固定整数 $N\ge2$，同时允许 $|h|\le a/N$，取 $a$ 足够小使 $Ba\le 1/4$。由上界与 $F_1=0$，
$$
\sup_{K_r}\|F_{h,N}-F_0\|
\le LB^2 |h|^2\sum_{j=2}^{\infty}j^2(Ba)^{j-2}.
\tag{4.10}
$$
梯度差满足同一界乘以 $\|J\|$，再从 $z_*$ 沿线段积分，得到（4.8）的 Hamilton 函数界。

在 $\tau\in[0,1]$ 上求解 $w'=h F_{h,N}(w)$、$w(0)=z\in K$。由（4.10）知向量场一致有界，Cauchy 导数估计给出 $K_{r/2}$ 上一致的导数界。再缩小 $a$，积分方程的 Picard 迭代在以 $z$ 为中心、半径 $r/2$ 的连续路径闭球中为压缩，每次迭代在 $h$ 上全纯，一致极限亦全纯。因此末值 $\Psi_{h,N}(z)=w(1)$ 在 $|h|\le a/N$ 内定义，位移有界于常数乘 $|h|$。它在实 $h$ 时就是 $F_{h,N}$ 的时间 $h$ 流。形式关系 $\exp(\mathcal L_h)=P_h$ 表明其拉回与 $S_h$ 的拉回直到 $h^N$ 项都相同：对固定的 $h$ 作流的时间 Taylor 展开，再令流时间为 $h$，截去的导数算子从 $h^{N+1}$ 才产生贡献。因此在坐标上，$(S_h(z)-\Psi_{h,N}(z))/h$ 的前 $N$ 个系数全为零，其范数在圆周 $|h|=a/N$ 上有统一常数界。Cauchy 估计和几何级数求和给出
$$
\|S_h(z)-\Psi_{h,N}(z)\|\le C|h|(|h|N/a)^N
\qquad (|h|N/a\le 1/2).
$$
现在取 $N=\lfloor a/(2h)\rfloor$，并令 $h$ 足够小使 $N\ge a/(4h)$，即得到（4.8）的第二个界，可取 $\gamma=a(\log 2)/4$。

由（4.10），$H_{h,N}$ 在 $K_{r/2}$ 上的梯度一致有界。$S_h(z)$ 与 $\Psi_{h,N}(z)$ 从 $K$ 出发都位于其中，二者的连线也在其中。修正量沿 $\Psi_{h,N}$ 保持，故（4.8）给出每步 $|H_{h,N}(S_h(z))-H_{h,N}(z)|\le C h e^{-\gamma/h}$。从 $z_0$ 到 $z_n$ 求和，再用两端的 $O(h^2)$ 差，便得到（4.9）。对 $nh\le e^{\gamma/(2h)}$，第二项至多 $C e^{-\gamma/(2h)}=O(h^2)$。

**例题 4.8（从能量界还能读出哪一侧）。** 取 $M=1$、$V(q)=(q^2-1)^2/4$，从 $(q,p)=(1,1/2)$ 出发。初始能量为 $1/8$，跨过中间点 $q=0$ 所需能量为 $1/4$。先取一个包含下水平集 $\{H\le 1/4\}$ 的实闭球作 $K$。从 $\{H\le 3/16\}$ 出发，小步在紧集上一致趋于恒等，必落入 $\{H\le 1/4\}$。若第一次离开 $\{H\le 3/16\}$ 发生在 $nh\le e^{\gamma/(2h)}$，到离开的那一步为止仍可用（4.9），于是 $H(z_n)\le 1/8+C h^2<3/16$，矛盾。故在该区间，$|q_n|\ge\sqrt{1-\sqrt{3}/2}$。位置每步变化是 $O(h)$，充分小的 $h$ 下跨不过这个禁区的两倍半宽，故一直有 $q_n>0$。这里能量把状态限制在两个分离的区域，额外的一步位移界才排除了从一个区域直接跳到另一个。

解析性给出的常数依赖于同一个复邻域上的大小界。若模型中频率随步长增大，这些常数不能直接当作一致常数，[第 55 章](55_impulse_method_and_numerical_resonances.md) 给出了 $h\omega$ 近于 $\pi$ 时的具体失稳。经典指数小缺损估计及长时间应用可参阅 [Hairer、Lubich 与 Wanner，Acta Numerica 12 (2003)，§4.4 定理 4.7 与 §5.1 定理 5.1 后的解析情形](https://doi.org/10.1017/S0962492902000144)。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（绕开交换子检查修正项）。** 在一维取 $M=1,V(q)=q^3/3$。对任意固定初值 $(q,p)$，直接将式（3.4）的两个整步分量展开到 $h^3$，再从 $\dot q=p,\ \dot p=-q^2$ 求真解的同阶展开。计算二者的三阶系数差，验证这正是 $X_{H_2}(q,p)$，其中 $H_2$ 由式（4.3）给出。只需小步局部流，不假设三次势能的轨道全局有界。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（换谁走两个半步）。** 在（4.1）中改用 $\phi_{X_T}^{h/2}\circ\phi_{X_V}^{h}\circ\phi_{X_T}^{h/2}$，用式（4.5）求其匹配到四阶的 $H+h^2H_2^{\mathrm{pos}}$。在 $M=1,V(q)=\omega^2q^2/2$ 时，把 $H_2^{\mathrm{pos}}$ 与速度 Verlet 的 $H_2$ 比较；判断二者是否仅相差一个常数。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（真正的周期势能）。** 取 $M=1$、$V(q)=\omega^2(1-\cos q)$，$\omega>0$。写出式（4.3）的修正项。虽然 $V$ 在直线上的下水平集可能无界，仍证明对任意固定初值及固定 $c>0$，在充分小的正固定步长下，所有 $nh\le c h^{-2}$ 的原能量变化至多为 $C h^2$。说明如何利用周期性取得与 $q$ 无关的单步误差界，并处理动量有界性。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（精确匹配也可能不唯一）。** 对第 4.4 节的振子，固定 $0<h<2/\omega$。在正定对角二次式 $K_{a,b}(q,p)=(a p^2+b q^2)/2$（$a,b>0$）中，求全部使时间 $h$ 流等于 $S_h$ 的 $(a,b)$。若额外要求 $0<h\sqrt{ab}<\pi$，说明为什么只剩（4.7）。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（一阶辛 Euler 的首项与能量）。** 对（4.1）改用 $L_h=\phi_{X_T}^h\circ\phi_{X_V}^h$。求修正函数 $H_1$（相差常数视为相同），使 $H+h H_1$ 的时间 $h$ 流与 $L_h$ 相差 $O(h^3)$。再证明若正固定步长的数值点留在一个固定紧集内，则对任意固定 $c>0$ 和 $nh\le c h^{-1}$，原能量变化至多为 $C h$。

</div>

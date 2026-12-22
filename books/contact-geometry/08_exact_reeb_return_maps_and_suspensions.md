# 第八章　精确的 Reeb 返回映射与接触悬挂

沿一条周期 Reeb 轨道走一圈，速度方向本身总会被带回；真正有信息的是，一个稍微偏离轨道的点，绕一圈后在横截面上落在哪里。把这段运动换成横截面上的映射，可以同时记录轨道附近的变形和回来的时间。两份数据并不是独立的：因为 Reeb 速度在接触形式下恒等于一，返回时间的微分恰好是横截面原始一形式的改变量。本章先证明这条公式，再说明非退化轨道为什么可随扰动继续，以及怎样把一个满足精确条件的辛映射重新做成一段 Reeb 流。

## 8.1 返回时间的微分

设 $(M^{2n+1},\alpha)$ 为接触流形，$R$ 是 Reeb 场，$\varphi_s$ 为其局部流。令 $S,S'$ 为两个与 $R$ 横截的 $2n$ 维局部子流形，记 $\beta=\alpha|_{TS}$、$\beta'=\alpha|_{TS'}$。如果存在光滑到达时间 $\tau:S\to\mathbb R$，使 $P(x)=\varphi_{\tau(x)}(x)$ 落在 $S'$，则 $P$ 是给定到达分支的截面映射。对同一个截面，常选择首次正返回；局部论证也可只在某个已知回返时间附近使用，不默认它是最早一次。

**命题 8.1（精确返回公式）。** $d\beta,d\beta'$ 都是辛形式。到达映射局部为微分同胚，并满足
$$
P^*\beta'=\beta+d\tau,\qquad P^*d\beta'=d\beta.
\tag{8.1}
$$
特别地，当 $S'=S$ 时，局部返回映射是相对于原始一形式 $\beta$ 的精确辛映射。

**证明。** $d\alpha$ 在 $TM$ 中的核恰是 $\mathbb R R$，因为在接触平面上的限制非退化，而 $R$ 的收缩为零。横截意味着 $TS$ 是该核的一份补空间，所以 $d\alpha|_{TS}$ 非退化：若某 $v\in TS$ 与 $TS$ 下的所有向量配对为零，它与 $R$ 的配对也为零，于是 $v$ 落在核中，只能是零。$d\beta$ 又是闭的，故为辛；$S'$ 同理。

Reeb 流保持 $\alpha$，由 $\mathcal L_R\alpha=\iota_Rd\alpha+d(\alpha(R))=0$ 得到。对 $v\in T_x S$，链式法则给
$$
DP_x(v)=D_x\varphi_{\tau(x)}v+d\tau_x(v)\,R(P(x)).
$$
第一项在 $\alpha$ 下读成 $\alpha_x(v)$，第二项读成 $d\tau_x(v)$，即 (8.1) 的第一式；取外微分得到第二式。两边辛形式都非退化，因此 $DP$ 必单射：若 $DP(v)=0$，则 $d\beta(v,\cdot)=0$。同维的单射为同构，故逆函数定理给局部微分同胚。

到达时间的光滑性可由横截直接得到：若 $S'$ 局部由函数 $q=0$ 定义，且 $dq(R)\ne0$，则在一条已知到达轨道附近，方程 $q(\varphi_s(x))=0$ 在已知解时的 $s$ 导数非零。隐函数定理给唯一的附近到达分支 $\tau(x)$，而不是要求全流形每条轨道都返回。

## 8.2 非退化闭轨道是可持续的固定点

设 $p$ 位于一条周期为 $T>0$ 的 Reeb 轨道上，取过 $p$ 的横截面 $S$，以靠近 $T$ 的到达时间定义 $P$。于是 $P(p)=p$。在 $T_pM$ 中沿 $R(p)$ 投到 $\xi_p$ 的映射记为
$$
j_p(v)=v-\alpha_p(v)R(p),\qquad v\in T_pS .
$$
它是 $T_pS\to\xi_p$ 的辛线性同构：横截保证它可逆，减去的 $R$ 在 $d\alpha$ 核中，所以不改二形式读数。

**命题 8.2（两种线性返回读数相同）。** 在上面的固定点，
$$
j_p\circ DP_p=\bigl(D\varphi_T|_{\xi_p}\bigr)\circ j_p .
\tag{8.2}
$$
称该周期轨道在所选周期处**非退化**，是指 $DP_p$ 没有特征值 $1$。由 (8.2) 可等价地在接触平面上检查这一条件，而不需要选定某个横截面坐标。

**证明。** 将命题 8.1 中的导数公式用在 $p$；沿 $R$ 投影后，$d\tau_p(v)R(p)$ 消失。$D\varphi_T$ 保持 $\alpha$ 且把 $R$ 送到 $R$，所以和在出发点、到达点的沿 $R$ 投影交换，得到 (8.2)。辛性质来自 $j_p$ 保二形式以及 Reeb 流保持 $d\alpha$。若用同一轨道的某次整数遍历，应该用该遍历自己的时间 $T$ 检查，非退化不自动对所有遍历都成立。

**定理 8.3（小扰动中继续一条非退化轨道）。** 设 $\alpha_\epsilon$ 是参数 $\epsilon$ 在零附近的一族光滑接触形式，$\alpha_0=\alpha$。若 $\alpha$ 有一条在周期 $T$ 处非退化的闭 Reeb 轨道，则可在同一个局部截面找到随 $\epsilon$ 光滑变化的固定点与返回时间 $T_\epsilon$，且 $T_0=T$。于是得到附近的周期轨道族。

**证明。** $R_\epsilon$ 由 $\alpha_\epsilon(R_\epsilon)=1$ 与 $\iota_{R_\epsilon}d\alpha_\epsilon=0$ 的非退化线性条件唯一确定，光滑依赖 $\epsilon$。选择经过旧固定点的横截面 $S$，小扰动后仍横截。旧轨道在时长 $T$ 的紧时间段内存在，常微分方程对参数和初值光滑依赖，给附近轨道在这些时间的流。对上节的到达方程带参数用隐函数定理，得到光滑的 $P_\epsilon$ 和 $\tau_\epsilon$。在截面坐标中令 $F(\epsilon,x)=P_\epsilon(x)-x$，则 $D_xF(0,p)=DP_p-I$ 可逆。再用隐函数定理得唯一附近固定点 $p_\epsilon$，并令 $T_\epsilon=\tau_\epsilon(p_\epsilon)>0$。这给与原周期接近的返回；如果原 $T$ 不是最小周期，并未声称 $T_\epsilon$ 是最小周期。

**推论 8.4（周期的一阶变分）。** 对任何这样的光滑闭轨道族，令 $\gamma_\epsilon:\mathbb R/\mathbb Z\to M$ 按 $\partial_\theta\gamma_\epsilon=T_\epsilon R_\epsilon(\gamma_\epsilon)$ 参数化，则
$$
\frac{\mathrm d T_\epsilon}{\mathrm d\epsilon}\bigg|_{\epsilon=0}
=\int_0^T\dot\alpha_0(R)\bigl(\varphi_s(p)\bigr)\,\mathrm ds .
\tag{8.3}
$$

**证明。** Reeb 归一化给 $T_\epsilon=\int_{\mathbb R/\mathbb Z}\gamma_\epsilon^*\alpha_\epsilon$。对拉回求导，令 $Y$ 为沿 $\gamma_0$ 的轨道变分向量，积分中的三项分别来自 $\dot\alpha_0$、$\iota_Yd\alpha_0$ 与 $\mathrm d(\alpha_0(Y))$；这是拉回导数的 Cartan 公式，或可在局部坐标逐项求导得到。其中 $d\alpha_0(Y,\partial_\theta\gamma_0)=Td\alpha_0(Y,R)=0$，全微分项在闭圆周上积分为零。剩余项换回实际的 Reeb 时间 $s=T\theta$，得 (8.3)。这个公式与第七章的严格条件相合：若一个形式族有严格拉回，闭轨道的周期不变，积分必为零。

## 8.3 由精确辛映射重新造出 Reeb 流

**定理 8.5（带返回时间的接触悬挂）。** 设 $S^{2n}$ 是紧流形（可有边界），$\beta$ 为一形式且 $d\beta$ 非退化，$P:S\to S$ 是微分同胚。若有光滑 $\tau:S\to(0,\infty)$ 满足 $P^*\beta-\beta=d\tau$，令
$$
G(x,s)=(P(x),s-\tau(x)) \qquad (x,s)\in S\times\mathbb R .
$$
商 $(S\times\mathbb R)/\langle G\rangle$ 上有接触形式由 $\mathrm ds+\beta$ 下降而成。其 Reeb 流沿第二坐标增加；截面 $[x,0]$ 的首次正返回映射恰为 $P$，时间恰为 $\tau$。若给定的原函数还不正，可以加上足够大的常数，这不改变精确条件。

**证明。** $\tau$ 在紧 $S$ 上有正下界。每次正向作用 $G$ 都把 $s$ 降至少这一正数，反向则升至少同样多。因此作用自由，且一个紧集只可能与有限多个整数平移后的紧集相交，故得到光滑商流形（接触形式也可在局部互不相交的平移片直接下降）。计算
$$
G^*(\mathrm ds+\beta)=\mathrm ds-d\tau+P^*\beta=\mathrm ds+\beta .
$$
在乘积上其接触体积是 $\mathrm ds\wedge(d\beta)^n$，处处非零，且 $\partial_s$ 恰满足 Reeb 的两个条件。$G$ 保持此向量场，所以流下降。对 $[x,0]$，时刻 $\tau(x)$ 的点 $[x,\tau(x)]=[P(x),0]$。若 $0<s<\tau(x)$，作用一次或更多次 $G$ 后高度严格为负，作用逆变换高度严格为正，都不可能落在高度零，故这就是首次返回。截面自身没有不同点被识别，因为非零次数的作用不可能使高度零回到零。

每条流线可在 $0\le s<\tau(x)$ 的条带中选到唯一代表（端面按 $P$ 配对）。对体积在这个条带中积分，得到总接触体积 $\int_S\tau(d\beta)^n$。这和上一章的严格体积比较使用的是同一种接触体积，不另除 $n!$。若 $S$ 有边界，商也可有边界；这个构造不自动在边界外面再添一块闭合流形。

**例 8.6（圆盘扭转有可变的返回时间）。** 取圆盘坐标 $I=(x^2+y^2)/2$ 和角 $\theta$，令 $\beta=\tfrac12(x\,\mathrm dy-y\,\mathrm dx)=I\,\mathrm d\theta$，扭转映射 $P(I,\theta)=(I,\theta+a+bI)$，其中 $b\ge0$。圆心处用复坐标写为 $z\mapsto e^{i(a+b|z|^2/2)}z$，故无极坐标奇点。计算
$$
P^*\beta-\beta=bI\,\mathrm dI,\qquad \tau(I)=T_0+\tfrac b2 I^2,\quad T_0>0.
$$
定理 8.5 给一个接触悬挂。圆心固定点的周期为 $T_0$；它的线性返回是旋转角 $a$，故当 $a\notin2\pi\mathbb Z$ 时该周期处非退化。若某个正半径上的 $a+bI$ 按 $2\pi$ 取模是有理转角，最少 $q$ 次扭转返回，则那圈对应轨道的周期为 $q\,\tau(I)$：每次迭代的半径固定，但不同半径可读出不同的返回时间。

精确返回公式的研究背景可见 [Abbondandolo、Lange 与 Mazzucchelli，Lemma 3.6](https://www.numdam.org/item/10.5802/jep.195.pdf) 以及 [Hutchings, *Mean action and the Calabi invariant*](https://arxiv.org/abs/1509.02183)。这里的证明只用局部横截面和给定的精确映射，并未断言任意 Reeb 流都存在全局截面。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 给定一个局部返回映射 $(P,\tau)$，将截面沿 Reeb 流移动一小段可变的时间 $\sigma(x)$，得到嵌入 $B(x)=\varphi_{\sigma(x)}(x)$ 的新横截面。求新截面上的回返映射与时间，证明新拉回原始形式为 $\beta+d\sigma$，并核对 (8.1) 在这次变换下仍成立。只需比较对应的局部返回分支。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 若一个连通截面有全局返回 $(P,\tau)$，证明 $P$ 严格保持 $\beta$ 当且仅当 $\tau$ 为常数。对于任意正整数 $k$，求 $P^k$ 的原始形式改变量和累计返回时间，并解释周期点为什么沿相同的截面绕行几次都要计入各次返回时间。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 在第六章的椭球面 $\{|z_1|^2/a+|z_2|^2/b=1\}$ 上，取 $\arg z_1=0,\ z_1>0$ 作为横截面，以 $w=z_2$ 为坐标。求该圆盘上的原始一形式、完整返回映射和返回时间，分别核对精确条件以及圆心的非退化条件。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 在 $a/b\notin\mathbb Z$ 的椭球面上，选第一轴圆，其周期为 $\pi a$。若将原接触形式改为 $\alpha_\epsilon=e^{\epsilon h}\alpha$、$h=(\operatorname{Re}z_1)^2/a$，证明附近有一族周期轨道，求周期在零参数处的导数。若把 $h$ 替换为 $\operatorname{Re}z_1/\sqrt a$，此导数又如何？

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 在圆柱 $S=(\mathbb R/2\pi\mathbb Z)\times\mathbb R$ 上令 $\beta=I\,\mathrm d\theta$，考虑 $P(\theta,I)=(\theta,I+\ell)$，$\ell\ne0$。证明它保辛，却不可能作为整个该截面上以 $\beta$ 为原始形式的 Reeb 返回映射。把截面原始形式替换为 $\beta+\mathrm d\sigma$ 能消除这个障碍吗？

</div>

# 第十一章　Liouville 领圈、完备化与精确配边

第六章从一张接触型超曲面读出了 Reeb 场。本章把位置挪到流形的真正边界：知道一侧的辛形式与原始一形式以后，能否把边界外再接上一截，甚至一直延伸出去？能否把两块带边界的精确辛流形拼成一块，而不在接缝附近重新找原始一形式？这两个问题由同一个指数领圈解决，但需要区分 Liouville 场沿哪一侧穿过边界。

## 11.1 Liouville 领圈的原始一形式

设 $W$ 是紧的 $2n$ 维光滑带边界流形，$n\ge1$，$\lambda$ 是一形式，$\omega=d\lambda$ 为辛形式，按 $\omega^n$ 定向。记 $Y$ 为
$$
\iota_Y\omega=\lambda
$$
唯一决定的 Liouville 向量场。若 $Y$ 横截整个边界，则每个连通分支上它或处处指外、或处处指内；分别记作 $M_+$ 和 $M_-$ 的分支。称 $(W,\lambda)$ 为**精确 Liouville 配边**，在只含正边界时也称**Liouville 域**。记 $\alpha_\pm=\lambda|_{TM_\pm}$。正负这里说的是相对于 $W$ 的穿越方向；两端各自的接触定向始终由 $\alpha_\pm\wedge(d\alpha_\pm)^{n-1}$ 给出。

**命题 11.1（指数领圈与定向）。** $\alpha_\pm$ 是接触形式，且其定向在正边界同于 $W$ 的边界定向，在负边界与之相反。用 $Y$ 的流 $\varphi_Y^s$ 作领圈坐标，有
$$
(s,x)\longmapsto\varphi_Y^s(x),\qquad
\lambda=e^s\alpha_\pm,\qquad
\omega=e^s(ds\wedge\alpha_\pm+d\alpha_\pm).
\tag{11.1}
$$
正边界处的内部用 $-\varepsilon<s\le0$，负边界处的内部用 $0\le s<\varepsilon$。

**证明。** 在边界切空间上，
$$
(\iota_Y\omega^n)|_{TM_\pm}
=n\alpha_\pm\wedge(d\alpha_\pm)^{n-1}.
$$
由于 $Y$ 横截边界，左侧是处处非零的最高次形式；当 $Y$ 指外时给边界正向，指内时取反。这证明接触性与定向。$Y$ 的局部流在边界领圈存在，由横截性和逆函数定理给出局部参数（可先在边界外局部延拓光滑向量场）。紧性允许缩到同一个 $\varepsilon$，使流参数图在整条边界附近单射：否则会有靠近时间零的两组相撞参数，取边界上的收敛子列后，两底点给同一极限，并落进同一局部可逆图，矛盾。领圈在哪一侧由 $Y$ 的出入方向决定。

恒等式 $\lambda(Y)=\omega(Y,Y)=0$ 和 Cartan 公式给 $\mathcal L_Y\lambda=\iota_Yd\lambda+d(\lambda(Y))=\lambda$。所以沿流 $\varphi_Y^{s*}\lambda=e^s\lambda$。又领圈中 $\partial_s$ 被送到 $Y$，$\lambda$ 不含 $ds$ 分量；因此领圈中的原始形式正是 $e^s\alpha_\pm$，再求外微分就得式 (11.1)。

## 11.2 完备化与严格匹配的拼接

对 Liouville 域的每条正边界，在 $s=0$ 向外接上 $[0,\infty)\times M_+$，接上的一端用 $\lambda=e^s\alpha_+$。由命题 11.1，拼接处两侧写法相同，得到一个无边界的精确辛流形，称为**完备化**。它是 Liouville 流意义下的完备化：新端上 $Y=\partial_s$，因此不能在有限流时跑到 $s=\infty$；任意有界流时的轨道，其在端上的 $s$ 有界，连同紧的原域落在紧集里，常微分方程延拓定理使轨道在两个方向上都可继续。这不是在说一个未指定黎曼度量的距离完备性。

**命题 11.2（原始形式可拼接的条件）。** 设 $W_1$ 的一条正边界与 $W_2$ 的一条负边界，由微分同胚 $\psi$ 识别，并满足 $\psi^*\alpha_{2,-}=\alpha_{1,+}$。则可以沿此拼成精确 Liouville 配边；每一块原来的 $\lambda$ 都不需要改。

**证明。** 在第一块用 $s\le0$ 的领圈，在第二块用 $s\ge0$ 的领圈。以 $(s,x)$ 与 $(s,\psi(x))$ 对应的方式统一领圈坐标；拼接后的接缝邻域就是 $(-\varepsilon,\varepsilon)\times M_{1,+}$。两边的原始形式都写成 $e^s\alpha_{1,+}$，所以连成光滑的 $\lambda$，其微分在缝处仍非退化。未被使用的边界依旧是正边界或负边界，定向恰按命题 11.1。若只知道接触超平面相同，只能保证 $\psi^*\alpha_{2,-}=f\alpha_{1,+}$，其中 $f>0$；直接把两个零层相贴，一形式值一般就不同。这里没有把允许修改领圈的更一般拼接问题误当成否定结论。

**例题 11.3（单位余切盘丛）。** 在 $T^*Q$ 上取典范一形式 $\lambda=p\,dq$，$Q$ 是闭黎曼流形。坐标里 $\iota_{\sum_j p_j\partial_{p_j}}d\lambda=\lambda$，所以 $Y$ 是径向余切伸缩场。单位盘丛 $\{|p|_q\le1\}$ 的边界是 $Y$ 的正边界，且外接端用 $(s,q,p/|p|_q)\mapsto(q,e^s p/|p|_q)$ 正好覆盖 $\{|p|_q\ge1\}$。因此其完备化是整个 $T^*Q$，并保留全局 $\lambda$。更一般的背景可参阅 [Cieliebak 与 Eliashberg 关于 Stein 和 Weinstein 的专著](https://opus.bibliothek.uni-augsburg.de/opus4/frontdoor/index/index/docId/37288)。

## 11.3 Stokes 定理与边界接触体积

令接触体积 $\operatorname{Vol}_\alpha(M)=\int_M\alpha\wedge(d\alpha)^{n-1}$，其中以接触定向积分。由 Stokes 定理，
$$
n!\operatorname{Vol}_\omega(W)
=\int_W\omega^n
=\int_{M_+}\alpha_+\wedge(d\alpha_+)^{n-1}
 -\int_{M_-}\alpha_-\wedge(d\alpha_-)^{n-1}.
\tag{11.2}
$$
这里 $\operatorname{Vol}_\omega(W)=\int_W\omega^n/n!$；正负号依赖于接触定向与外向边界定向的比较，不由“边界在图上画在上方还是下方”决定。非空配边的辛体积为正，所以正端接触体积总和严格大于负端。特别地，同一具体接触形式既作唯一入口又作唯一出口时，不可能有正体积的精确 Liouville 配边；单说两端的接触平面场同构则不够，因为接触体积也依赖形式的尺度。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 在标准 $\mathbb R^4$ 上取 $\lambda=\frac12\sum_{j=1}^2(x_j\,dy_j-y_j\,dx_j)$，求半径 $R$ 球的 Liouville 场，并从欧氏体积与式 (11.2) 两侧求其边界接触体积。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 给闭接触流形 $(M^{2n-1},\alpha)$，在 $[a,b]\times M$ 取 $\lambda=e^s\alpha$，$a<b$。辨认两端的正负，分别用直接积分和式 (11.2) 计算辛体积。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 在第 11.2 节的拼接中，若只知道 $\psi^*\alpha_{2,-}=c\alpha_{1,+}$，其中 $c>0$ 是常数，证明可通过在整个 $W_2$ 上统一缩放原始一形式达到严格匹配。缩放怎样改变 $Y_2$、$W_2$ 的辛体积与接触形式？

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 证明非空紧的无边界流形不能承载精确辛形式。指出闭性的作用；不要求使用全局 Liouville 流。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 在闭流形 $Q$ 的余切丛中，令半径分别为 $r_1<r_2$ 且 $r_1>0$ 的两个余切球面为夹层边界。写出径向领圈与两端的接触形式，并说明当 $r_1\downarrow0$ 时为何不能把零截面当作一条负接触边界。

</div>

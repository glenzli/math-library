# #h-abd1e71802303530 度量导数与弧长

令 $(X,d)$ 为度量空间，$\gamma:[a,b]\to X$。若存在非负 $g\in L^1(a,b)$，使
$$
                  d(\gamma(s),\gamma(t))\le\int_s^t g(r)\,dr
                              \qquad (a\le s\le t\le b),
 \tag{28.1}
$$
称 $\gamma$ 为绝对连续曲线。这个条件自动给出连续性；若曲线的 Lipschitz 常数为 $K$，可以取 $g\equiv K$。定义它在子区间上的长度为
$$
       \operatorname{Len}_{[s,t]}(\gamma)
             =\sup_{\{u_i\}}\sum_i d(\gamma(u_i),\gamma(u_{i-1})),
$$
上确界取遍所有包含 $s,t$ 的有限分割。把一个额外时刻插进分割不会减小这笔和；由此可知相邻两段的长度相加等于合并后的总长度。由 (28.1) 逐段求和，$\operatorname{Len}_{[s,t]}\le\int_s^t g$。

定理 #h-d9fdfb3c73d29b36（度量导数和弧长积分）：对绝对连续曲线，极限
$$
                 |\dot\gamma|(t)=
                 \lim_{\substack{h\to0\\ t+h\in[a,b]}}
                  \frac{d(\gamma(t+h),\gamma(t))}{|h|}
 \tag{28.2}
$$
在几乎处处的时刻存在。这个量可由可测函数表示，最小地控制 (28.1)，并满足
$$
           \operatorname{Len}_{[s,t]}(\gamma)=
                         \int_s^t |\dot\gamma|(r)\,dr .
 \tag{28.3}
$$

**证明。** 曲线像是一个紧度量空间，选其中一个可数稠密集 $(q_j)$。实值读数 $u_j(t)=d(\gamma(t),q_j)$ 满足 $|u_j(t)-u_j(s)|\le\int_s^t g$，故每个 $u_j$ 是绝对连续的，其导数模几乎处处不超过 $g$。取共同的满测度集合，令 $m(t)=\sup_j|u_j'(t)|$，在其余零测集上置零。这样 $m$ 可测、可积。稠密性还使
$$
     d(\gamma(t),\gamma(s))=\sup_j|u_j(t)-u_j(s)|
                              \le\int_s^t m(r)\,dr .
 \tag{28.4}
$$
等号一侧由三角不等式控制，另一侧可以挑 $q_j$ 趋近于 $\gamma(s)$ 来取到极限；不需要整个空间都可分。

在所有 $u_j$ 有导数且 $t$ 为 $m$ 的 Lebesgue 点处，(28.4) 除以 $|h|$ 给极限上界 $m(t)$。反过来，$d(\gamma(t+h),\gamma(t))\ge |u_j(t+h)-u_j(t)|$ 对任意 $j$ 成立，先取极限下界再取 $j$ 的上确界，给同一个 $m(t)$。所以 (28.2) 存在且等于 $m(t)$。由 (28.4)，它可以取代 (28.1) 的控制函数；任意其他这样的 $g$ 用同样差商或上述构造都必须几乎处处大于等于它。

最后令 $s_\gamma(t)=\operatorname{Len}_{[a,t]}(\gamma)$。长度的可加性和 (28.1) 说明 $s_\gamma$ 绝对连续。比较 $t$ 与 $t+h$ 两端的距离和该段长度，得 $|\dot\gamma|\le s_\gamma'$ 几乎处处。反过来由 (28.4) 累加每段长度得 $s_\gamma(t)-s_\gamma(s)\le\int_s^t m$。积分两边的导数界，刚好夹住 (28.3)。$\square$

推论 #h-5c870cb01d4b533b（弧长重参数）：若 $L=\operatorname{Len}_{[a,b]}(\gamma)>0$，存在唯一 $1$-Lipschitz 曲线 $\widehat\gamma:[0,L]\to X$，使 $\gamma(t)=\widehat\gamma(s_\gamma(t))$。它在每个 $[v_1,v_2]\subset[0,L]$ 上的长度均为 $v_2-v_1$，因此度量速度几乎处处为一。

**证明。** 若 $s_\gamma(t)$ 在两时间相同，这段的长度为零，因而两端曲线点相同。故以 $s_\gamma(t)$ 为输入定义 $\widehat\gamma$ 不产生歧义，并因 $s_\gamma$ 连续地取遍整个区间而唯一。原曲线两点的距离不超过两时刻之间的长度，故新参数下为 $1$-Lipschitz。对 $v_1<v_2$ 选择两个原时刻 $s,t$ 对应这两值。将原曲线上该段的任意分割用 $s_\gamma$ 映到新参数中，同值点只需保留一次；折线长度不变，故原段长度 $v_2-v_1$ 不大于新段长度。反向由 $1$-Lipschitz 直接得到。由 @h-d9fdfb3c73d29b36 的弧长等式 对各子区间积分可知新速度为一几乎处处。若 $L=0$，原曲线为常值，只需把新参数区间退化为一个点。$\square$

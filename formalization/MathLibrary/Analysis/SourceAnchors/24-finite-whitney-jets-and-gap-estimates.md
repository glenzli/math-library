# #h-6a4e6d0871d9de85 有限阶 Whitney 余项与间隙多项式

令 $E\subset\mathbb R$ 是非空紧集，$m\ge1$ 为整数。设 $f_j:E\to\mathbb R$ 连续，其中 $0\le j\le m$。对 $p\in E$ 定义
$$
 P_p(x)=\sum_{j=0}^m\frac{f_j(p)}{j!}(x-p)^j,
 \quad P_p^{(j)}(p)=f_j(p).
$$
这些数据称为阶数为 $m$ 的 jet（有限阶导数数据）。定义相容余项模
$$
 \omega(r)=\sup_{\substack{p,q\in E\\0<|q-p|\le r}}
 \max_{0\le j\le m}\frac{|f_j(q)-P_p^{(j)}(q)|}{|q-p|^{m-j}}.
$$
空集合上取上确界为零。最高阶项的分母为一。相容条件为
$$
 \lim_{r\downarrow0}\omega(r)=0. \tag{34.1}
$$

命题 #h-9fcb084466edf63a（条件的必要性）：若存在 $F\in C^m(\mathbb R)$ 满足 $F^{(j)}|_E=f_j$，则 (34.1) 成立。

**证明。** 在包含 $E$ 的紧区间内，记 $F^{(m)}$ 的连续性模为 $\eta$。对 $j<m$，Taylor 公式的积分余项给出
$$
 \begin{aligned}
 F^{(j)}(q)-P_p^{(j)}(q)
 &=\frac1{(m-j-1)!}\int_p^q(q-t)^{m-j-1}\\
 &\qquad\cdot(F^{(m)}(t)-F^{(m)}(p))\,dt .
 \end{aligned}
$$
带方向的积分在 $q<p$ 时也成立。取绝对值得
$$
 |F^{(j)}(q)-P_p^{(j)}(q)|
 \le\frac{\eta(|q-p|)}{(m-j)!}|q-p|^{m-j}.
$$
最高阶项也直接由 $\eta$ 控制。所以 $\omega(r)\le\eta(r)\to0$。证毕。

取光滑函数 $\chi:\mathbb R\to[0,1]$，在 $t\le1/4$ 时为零，在 $t\ge3/4$ 时为一。第三十二章的平坦截断给出这种函数。对 $E$ 补集的一个有界连通区间 $(a,b)$，设 $\ell=b-a>0$，两端均属于 $E$。在此区间定义
$$
 F(x)=P_a(x)+\chi\left(\frac{x-a}{\ell}\right)(P_b(x)-P_a(x)). \tag{34.2}
$$
它在两端附近恰等于对应多项式，所有指定导数因而自动匹配。

引理 #h-a4d4d8909dbdfb87（相邻多项式的定量比较）：在 $a\le x\le b$ 上，对于 $0\le j\le m$，
$$
 |(P_b-P_a)^{(j)}(x)|\le C_m\omega(\ell)\ell^{m-j}. \tag{34.3}
$$
进一步，定义 $F$ 如 (34.2)，则对任一端点 $q\in\{a,b\}$，
$$
 |F^{(j)}(x)-P_q^{(j)}(x)|\le C_{m,\chi}\omega(\ell)\ell^{m-j}. \tag{34.4}
$$

**证明。** 以 $b$ 为中心作精确 Taylor 展开：
$$
 (P_b-P_a)^{(j)}(x)=
 \sum_{k=j}^m\frac{f_k(b)-P_a^{(k)}(b)}{(k-j)!}(x-b)^{k-j}.
$$
第 $k$ 项的绝对值至多为 $\omega(\ell)\ell^{m-k}\ell^{k-j}/(k-j)!$。有限求和即得 (34.3)。在 (34.2) 中应用乘积求导，截断函数的 $s$ 阶导数产生 $\ell^{-s}$，乘在差多项式的 $j-s$ 阶导数上正好给出 $\ell^{-s}\ell^{m-j+s}=\ell^{m-j}$。若以 $P_b$ 为基准，将式子写成 $P_b+(1-\chi)(P_a-P_b)$ 即可同理证明。证毕。

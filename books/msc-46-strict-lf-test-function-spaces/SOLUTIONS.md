# 习题解答

## 第一章　测试函数的支撑为什么不能随序列逃走

<div data-mb-solution="sol-strict-lf-01-01" data-mb-for="strict-lf-01-01">

**1.1** 每个点取值在 $E$ 上连续，因为 $|f(x)|\leq p_0(f)$。因此 $E_R^*=\bigcap_{|x|>R}\{f:f(x)=0\}$ 作为闭集的交是闭的。选整数 $J\geq R$，使 $E_R^*\subseteq E_J$。由命题 1.1，从 $E$ 诱导到 $E_J$ 的拓扑恰由各 $p_m$ 生成，再限制到 $E_R^*$，得到的也就是各 $p_m|_{E_R^*}$ 生成的拓扑。

</div>

<div data-mb-solution="sol-strict-lf-01-02" data-mb-for="strict-lf-01-02">

**1.2** 每个 $g_n$ 的支撑都包含在 $\operatorname{supp}\eta$ 中，且 $p_0(g_n)\leq\|\eta\|_\infty$。然而 $g_n'(0)=n$，因为 $\sin(0)=0$、$\cos(0)=1$、$\eta(0)=1$。所以 $p_1(g_n)\geq n$，由有界集判据，$\{g_n:n\geq1\}$ 在 $E$ 中不有界。

</div>

<div data-mb-solution="sol-strict-lf-01-03" data-mb-for="strict-lf-01-03">

**1.3** 每个测试函数只有有限多个点 $3j$ 落在它的支撑内，所以 $T$ 的和有定义。限制到 $E_J$ 后，只留下 $3j\leq J$ 的有限项。若存在这样的项，则取其最大指标 $m_J$，每项都由 $p_{m_J}(f)$ 控制。若无这样的项，则该阶段上的限制为零。因此每个阶段上 $T$ 连续，命题 1.1 给出整体连续性。

要排除统一的 $m$，固定一个 $j>m$。取 $\eta\in C_c^\infty((-1/4,1/4))$ 在零点附近恒为一，令 $\theta(u)=u^j\eta(u)/j!$，于是 $\theta^{(j)}(0)=1$。对 $0<\varepsilon<1$ 取

$$
f_\varepsilon(x)=\varepsilon^j\theta\bigl((x-3j)/\varepsilon\bigr).
$$

其支撑不含其他 $3i$，而 $f_\varepsilon^{(j)}(3j)=1$，所以 $T(f_\varepsilon)=1$。对 $0\leq k\leq m$，$k$ 阶导数的一致范数等于 $\varepsilon^{j-k}\|\theta^{(k)}\|_\infty$，故 $p_m(f_\varepsilon)\to0$。不存在统一的 $C$ 使 $|T(f_\varepsilon)|\leq Cp_m(f_\varepsilon)$。

</div>

<div data-mb-solution="sol-strict-lf-01-04" data-mb-for="strict-lf-01-04">

**1.4** 假设 $(U_j)_{j\geq1}$ 是可数零点邻域基。换成前 $j$ 个邻域的交后，可假设它递减。取 $\eta\in C_c^\infty((-1/4,1/4))$ 满足 $\eta(0)=1$，对每个 $j$ 选充分小的正数 $a_j$，使 $f_j(x)=a_j\eta(x-3j)$ 属于 $U_j$。选择能做到是因为在固定方向上作标量缩放趋于零。由邻域基的递减性，$f_j\to0$。但 $f_j(3j)=a_j>0$，所以这些函数不可能有共同紧支撑，与定理 1.2 矛盾。

</div>

<div data-mb-solution="sol-strict-lf-01-05" data-mb-for="strict-lf-01-05">

**1.5** 求导保持支撑不超出原区间，且 $p_m(Df)\leq p_{m+1}(f)$，所以它在每个 $E_j$ 上连续进入同一阶段。对固定 $a$，平移把 $E_j$ 送到 $E_{j+\lceil|a|\rceil}$，且 $p_m(\tau_a f)=p_m(f)$，故每个阶段的限制也连续。命题 1.1 给出它们在 $E$ 上的连续性。

若 $a_n\to0$，这些位移有界，所以固定 $f$ 的平移列连同 $f$ 本身都有共同的紧支撑区间。对每个 $k$，紧支撑连续函数 $f^{(k)}$ 在实线上一致连续，因此 $\sup_x|f^{(k)}(x-a_n)-f^{(k)}(x)|\to0$。对 $k\leq m$ 取有限最大值得 $p_m(\tau_{a_n}f-f)\to0$。由定理 1.2，即为所需的 LF 收敛。

</div>

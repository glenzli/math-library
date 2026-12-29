# #h-25b7eda6ec61130b 参数片的密度与放大

引理 #h-6391119fd96900c0（一个参数片的放大）：设 $\gamma$ 是定义在有界闭区间上的 Lipschitz 曲线，Borel 参数集 $A$ 上的限制双 Lipschitz，且 $\gamma$ 在 $A$ 各点可微而速度非零。令 $G=\gamma(A)$。对 $\mathcal H^1$ 几乎处处的 $x=\gamma(t)$，令 $v=\gamma'(t)$、$L=\mathbb Rv$。则
$$
\lim_{r\downarrow0}\frac{\mathcal H^1(G\cap B(x,r))}{2r}=1,
\tag{11.2}
$$
而且对任一连续紧支撑的测试函数 $\varphi$，
$$
\lim_{r\downarrow0}\frac1r\int_G
\varphi\!\left(\frac{y-x}{r}\right)d\mathcal H^1(y)
=\int_L\varphi\,d\mathcal H^1.
\tag{11.3}
$$

**证明。** 记双 Lipschitz 下界为 $m>0$，并将 $h(s)=\mathbf1_A(s)|\gamma'(s)|$ 在参数区间外延拓为零。由一维 Lebesgue 微分定理，几乎每个 $t\in A$ 都是 $h$ 的 Lebesgue 点，即
$$
\lim_{\delta\downarrow0}\frac1{2\delta}
 \int_{t-\delta}^{t+\delta}|h(s)-|v||\,ds=0.
$$
异常参数集的像由命题 3.2 仍为 $\mathcal H^1$ 零测。可以另外删去两个区间端点。对这样的 $t$，若 $\gamma(s)\in G\cap B(x,r)$，则 $|s-t|<r/m$，所以所有相关 $s$ 都进入可微性控制的区域。给 $0<\varepsilon<|v|$，足够靠近 $t$ 时有
$$
(|v|-\varepsilon)|s-t|\le|\gamma(s)-x|
\le(|v|+\varepsilon)|s-t|.
$$
因此像球的 $A$ 中原像，同时包含半径 $r/(|v|+\varepsilon)$ 的参数区间在 $A$ 中的部分，又包含于半径 $r/(|v|-\varepsilon)$ 的参数区间。由第十章的单射块长度公式，这些集合的像测度等于相应的 $h$ 积分。除以 $2r$ 后，上、下极限便夹在 $|v|/(|v|+\varepsilon)$ 与 $|v|/(|v|-\varepsilon)$ 之间；让 $\varepsilon\downarrow0$ 得 (11.2)。可微性还给 $\operatorname{dist}(\gamma(s)-x,L)=o(|s-t|)$，而 $m|s-t|\le|\gamma(s)-x|$，故对每个固定锥宽，球足够小时 $G$ 全在锥内。

证明 (11.3) 时，可对 (10.4) 分正负部使用带权积分，再作代换 $s=t+ru$，将左边写成
$$
\int_{\mathbb R}
\varphi\!\left(\frac{\gamma(t+ru)-\gamma(t)}r\right)h(t+ru)\,du
$$
（原区间以外的被积项定义为零）。若 $\varphi$ 的支撑含在半径 $A_0$ 的球内，双 Lipschitz 下界使左侧只需看 $|u|\le A_0/m$，极限被积项 $\varphi(vu)$ 也有有界支撑。取一个覆盖这两种支撑的固定有界 $u$ 区间。在其上，可微性使差商一致趋于 $vu$，故测试函数项一致收敛。Lebesgue 点性质使 $h(t+ru)$ 在同一区间内以 $L^1$ 意义趋于常数 $|v|$（把积分再用 $s=t+ru$ 换回即可）；而测试函数有界，所以积分趋于 $\int_{\mathbb R}\varphi(vu)|v|\,du$，这就是 $L$ 上的长度积分。这里选出的好点与测试函数无关，每个这样的点都同时满足所有 (11.3)。

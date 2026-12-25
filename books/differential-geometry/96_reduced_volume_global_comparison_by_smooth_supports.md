# 第九十六章　约化距离在割集不可微时，如何仍然得到整个流形上的单调量

上一章在最小路径随端点光滑变化的区域建立了约化距离的共轭热次解关系，但在割集处，直接计算其 Hessian 并不合法。要越过这一障碍，不一定要先证明约化距离在几乎处处具有二阶导数。本章从任意一条已经达到最小作用量的路径出发，用它构造一个光滑的局部支撑函数；然后通过热方程的比较，把点态支撑信息直接转化为全流形上的积分单调性。

## 96.1 最小作用量对端点及终时间连续

沿用第九十四章的设定：$M$ 为非空紧闭连通 $n$ 维流形，$g(\tau)$ 是在 $[0,T]$ 上给定的光滑反向 Ricci 流；基点 $p$ 在 $\tau=0$ 固定，$L(q,\tau)$ 与 $\ell(q,\tau)=L/(2\sqrt\tau)$ 分别由 (94.1)、(94.2) 定义。只考虑 $\tau>0$。

先把第九十四章的作用量用共同参数区间 $[0,1]$ 表示。令 $b=\sqrt\tau$，取 $\eta(z)=\sigma(bz)$；(94.3) 变为
$$
 \mathcal I_b(\eta)
  =\int_0^1\left[
    \frac{|\eta'(z)|^2_{g(b^2z^2)}}{2b}
                    +2b^3z^2R(\eta(z),b^2z^2)\right]dz .
 \tag{96.1}
$$
若 $b$ 取在某个正的紧区间，所有 $g(b^2z^2)$ 与固定度量 $g(0)$ 一致双边可比，势能项也一致有界。

取 $(q_j,\tau_j)\to(q,\tau)$，其中 $\tau>0$。对每个 $(q_j,\tau_j)$ 选一条最小路径 $\eta_j$，它们的作用量由 (94.4) 一致有上界，端点都在紧流形中。因此 (96.1) 给一致的平方可积速度界。与第 94.2 节相同，先在取到下极限的子列上选一致收敛子列，再用有限坐标分段弱收敛速度与动能下半连续，得到一条从 $p$ 到 $q$ 的极限允许路径 $\eta$。这里终时参数 $b_j$ 也变化，但它趋向 $b>0$，所以动能系数依旧一致收敛到极限路径和 $b$ 所对应的正定系数，势能积分也收敛。这给
$$
 L(q,\tau)\le\mathcal I_b(\eta)\le\liminf_j L(q_j,\tau_j).
 \tag{96.2}
$$

反向的不等式可以由最小路径的竞争者直接得到。固定连接 $(p,0)$ 与 $(q,\tau)$ 的一条最小路径 $\eta$。选 $q$ 附近局部坐标，用一个沿 $\eta$ 的光滑终端位移（只在终端小段非零）把最后的端点移动到邻近的 $q'$，得到光滑路径族 $\eta_{q'}$，其中 $\eta_q=\eta$，且初端仍为 $p$。这样的变分在终端坐标图内可通过乘一个沿参数的光滑截断函数构造，令它在终端为一、离开终端小段为零。由 (96.1) 的光滑依赖，
$$
 L(q',\tau')\le\mathcal I_{\sqrt{\tau'}}(\eta_{q'})
       \longrightarrow \mathcal I_{\sqrt\tau}(\eta)=L(q,\tau).
$$
因此 $L$ 上半连续。与 (96.2) 合起来，$L$ 和 $\ell$ 在 $M\times(0,T]$ 上连续。这不意味着在任意端点处存在光滑依赖端点的最小路径族；上半连续的证明只使用一族可比较路径。

## 96.2 任意最小路径都给出一个光滑上支撑

现在固定任意正时空点 $(q,\tau)$，选定一条最小路径 $\sigma(r)$（$0\le r\le b=\sqrt\tau$）。沿它按 (95.4) 取变分场 $Y_i(s)$，$s=r^2$，终点 $Y_i(\tau)=e_i$ 为 $g(\tau)$ 正交单位基。上一章已经证明 $Y_i(r^2)$ 在新参数 $r$ 中光滑，初端为零，并有 $\langle Y_i,Y_j\rangle=(s/\tau)\delta_{ij}$。

在终端用固定度量 $g(\tau)$ 的法坐标 $z=(z^1,\ldots,z^n)$，即 $q_z=\exp_q^{g(\tau)}(\sum_i z^i e_i)$。对邻近的终时间 $\tau'=b'^2$，构造路径
$$
 \sigma_{z,b'}(r')
 =\exp_{\sigma(r)}^{g(r^2)}
                  \left(\sum_i z^iY_i(r^2)\right),
 \qquad r=\frac{b}{b'}r',\quad 0\le r'\le b'.
 \tag{96.3}
$$
注意指数映射内使用的是原路径参数 $r$ 上的参考度量，这只为了构造光滑竞争者；它的作用量依然在真正变化的 $g(r'^2)$ 下计算。这些路径均从 $p$ 到 $q_z$，且把 $r'/b'$ 换成固定参数后，依赖 $(z,b')$ 光滑。令 $\widehat L(q_z,\tau')$ 为此竞争路径的作用量，用 (94.3) 计算。由最小性，
$$
 L(q_z,\tau')\le\widehat L(q_z,\tau'),\qquad
 \widehat L(q,\tau)=L(q,\tau).
 \tag{96.4}
$$
所以 $\widehat L$ 是在基点处接触的光滑上支撑（即邻域内在原函数上方、接触点函数值相等），并不要求原函数有导数。令 $\widehat\ell=\widehat L/(2\sqrt{\tau'})$。

在接触点 $(q,\tau)$，一阶变分只需要这条选定的最小路径及我们构造的光滑**竞争者**族。固定终时间变化 $z$，(94.5) 的内部项由 $\mathcal L$-测地线方程消失，故 $\nabla_q\widehat L=2\sqrt\tau X(\tau)$。固定 $z=0$ 变化 $b'$ 时，竞争路径虽然未必最小，但在 $b'=b$ 正好是驻定路径，所以可重复第 94.4 节的终时间导数计算，得到 $\partial_\tau\widehat L=\sqrt\tau(R-|X(\tau)|^2)$。在接触点遂有
$$
 \nabla\widehat\ell=X(\tau),\qquad
 \partial_\tau\widehat\ell
       =\tfrac12(R-|\nabla\widehat\ell|^2)-\frac{\widehat\ell}{2\tau}.
 \tag{96.5}
$$

固定 $\tau'=\tau$，沿 $z=ae_i$ 变分时，(96.3) 恰使用上一章选定的第 $i$ 个变分场，而且终端为当前度量的测地线。故 $\widehat L$ 的 Hessian 在该方向上直接等于 (95.2) 的二阶变分。对 $i$ 求和、使用 (95.5) 的迹积分及其端点化简，可在接触点得到
$$
 \Delta\widehat\ell
     =\tfrac12(|\nabla\widehat\ell|^2-R)
                           -\frac{\widehat\ell}{2\tau}+\frac n{2\tau}.
 \tag{96.6}
$$
这里的等号来自固定的一族特殊竞争者，不是对整个 $\ell$ 的 Hessian 作等号断言。与 (96.5) 相加可见，选定的光滑上支撑在接触点满足上一章的不等式 (95.7)，事实上是该表达式的等号。

## 96.3 把距离上支撑变成热量下支撑

令
$$
 v(q,\tau)=(4\pi\tau)^{-n/2}\exp(-\ell(q,\tau)),\quad
 \mathcal A=\partial_\tau-\Delta_{g(\tau)}+R .
$$
由连续性，$v$ 是连续正函数。上节构造的
$\widehat v=(4\pi\tau')^{-n/2}\exp(-\widehat\ell)$ 在接触点满足
$$
 \widehat v\le v,\quad \widehat v(q,\tau)=v(q,\tau),
               \qquad \mathcal A\widehat v(q,\tau)\le0 .
 \tag{96.7}
$$
也就是说，任意正时空点都有一个满足微分不等式的光滑**下**支撑。我们利用这个性质来比较全局光滑正向共轭热解，而无需先求出 $v$ 在割集上的分布 Laplace。

取 $0<\tau_1<\tau_2\le T$，令 $w$ 是在 $[\tau_1,\tau_2]$ 上的光滑解 $\mathcal Aw=0$，初始满足 $w(\tau_1)\ge v(\tau_1)$。证明整个区间 $v\le w$：设 $C$ 足够大使 $C+R>0$ 在该紧时空段成立，并取
$$
 w_\epsilon=w+\epsilon e^{C(\tau-\tau_1)},\qquad\epsilon>0 .
$$
于是 $\mathcal A w_\epsilon>0$，而初始严格在 $v$ 之上。若发生首次接触，则由紧性和连续性，在某点 $(q_*,\tau_*)$（$\tau_*>\tau_1$）有 $w_\epsilon=v$，且在此前全域 $w_\epsilon>v$，在该时刻全域 $w_\epsilon\ge v$。

对该点使用 (96.7) 的下支撑 $\widehat v$。在它的定义邻域内，对所有此前足够接近的时间以及当前时刻均有 $w_\epsilon\ge v\ge\widehat v$，且接触点等号。于是光滑函数 $w_\epsilon-\widehat v$ 在当前空间最小点的 Laplace 非负、时间左导数非正，零阶项 $R(w_\epsilon-\widehat v)=0$。因此
$$
 \mathcal Aw_\epsilon(q_*,\tau_*)-\mathcal A\widehat v(q_*,\tau_*)\le0 .
$$
但第一项严格正、第二项非正，矛盾。可见始终 $v<w_\epsilon$，令 $\epsilon\downarrow0$ 得到 $v\le w$。这个比较在终时间发生接触时同样成立，因为只用时间左导数。证明只需光滑支撑性质，不需要引用一般黏性解与分布解的等价定理。

## 96.4 约化体积的全局单调性

定义
$$
 \widetilde V_p(\tau)=\int_M v(q,\tau)\,dV_{g(\tau)}(q).
 \tag{96.8}
$$
在正时间上被积函数连续非负，紧性使积分有限。为比较 $\tau_1,\tau_2$，先对 $v(\cdot,\tau_1)$ 取任意光滑近似**上函数** $v_j$，使它一致收敛到 $v(\cdot,\tau_1)$；例如取一致误差在 $1/j$ 内的光滑近似再加 $1/j$。令 $w_j$ 是从初始 $v_j$ 出发的方程 $\mathcal Aw_j=0$ 的光滑解，存在性仍是紧光滑时变度量上的标准线性抛物初值定理。由第 96.3 节，$v\le w_j$ 在该段成立。

反向 Ricci 流满足 $\partial_\tau dV_g=R\,dV_g$，所以
$$
 \frac d{d\tau}\int_M w_j\,dV_g
     =\int_M(\Delta w_j-Rw_j+Rw_j)dV_g=0
$$
（闭流形无边界）。因此
$$
 \widetilde V_p(\tau_2)\le\int_M w_j(\tau_2)dV_{g(\tau_2)}
      =\int_M v_j\,dV_{g(\tau_1)} .
$$
令 $j\to\infty$，由一致收敛和初时有限体积，得到
$$
 \boxed{\widetilde V_p(\tau_2)\le\widetilde V_p(\tau_1).}
 \tag{96.9}
$$
这一证明涵盖了割集上可能不可微的约化距离：下支撑让比较原理成立，积分则只对光滑方程的比较解进行。因此不需先证明 $v$ 的全局分布次解表达式，也没有把光滑域之外的区域直接删去。它证明了给定紧闭反向光滑 Ricci 流上的全局约化体积单调性。非紧情形的比较与积分还需要端部控制，本章不将该结论外推。

## 习题

<div data-mb-exercise="ch96-ex01">

**练习 96.1。** 对 (96.1)，计算 $b$ 变化时动能前因子和势能前因子的倍率。说明为什么在 $b$ 的正紧子区间中，最小路径的统一动能界仍能用于终时间变化下的紧性论证。

</div>

<div data-mb-exercise="ch96-ex02">

**练习 96.2。** 在构造 (96.3) 中验证初、终端条件，说明 $\widehat L$ 在固定 $\tau'=\tau$ 的终端法坐标第 $i$ 轴方向上的二阶导数正好由 (95.2) 给出，而不是由某个不同的最小路径给出。

</div>

<div data-mb-exercise="ch96-ex03">

**练习 96.3。** 推广第 96.3 节：设闭流形上 $\mathcal A_c=\partial_t-\Delta_{g(t)}+c(x,t)$，$c$ 光滑，连续函数 $u$ 在每个正时间点都具有满足 $\mathcal A_c\widehat u\le0$ 的光滑下支撑。证明若光滑函数 $w$ 满足 $\mathcal A_cw\ge0$ 且初始 $w\ge u$，则以后仍有 $w\ge u$。

</div>

<div data-mb-exercise="ch96-ex04">

**练习 96.4。** 给定在反向 Ricci 流上的任意非负光滑函数 $f$，满足 $\partial_\tau f=-\Delta f$（反向时间中的后向热方程），证明 $\int_M fv\,dV_g$ 在共同存在区间上不增加，使用第 96.4 节的同一个光滑比较过程。

</div>

<div data-mb-exercise="ch96-ex05">

**练习 96.5。** 对静止实直线的局部热算子 $\partial_t-\partial_{xx}$，令 $u(x,t)=|x|$（独立于时间），证明它在每点都有满足算子不等式 $\le0$ 的光滑下支撑；对 $u=-|x|$，证明在 $x=0$ 没有光滑下支撑。借此解释支撑的不等式方向为何不可随意互换。

</div>

[查看本章题解](SOLUTIONS.md#第九十六章)

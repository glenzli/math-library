# 第七十七章　Airy Fredholm 行列式的边缘极限：从 Poisson 化回到固定秩

上一章已经证明离散 Bessel 核在 $2t$ 附近，按 $t^{1/3}$ 的位置尺度归一后收敛到 Airy 核。但最长行是最右粒子的位置，知道核函数逐点收敛并不能立刻得到“右侧没有任何粒子”的概率收敛：这个事件牵涉一个无穷区域及任意阶的相关函数。这里利用核半正定与指数包络，严格控制容斥展开的全部阶次，将每阶离散行列式和化为相应积分。得到的极限是 Airy 核 Fredholm 行列式，即 Tracy–Widom 的 $F_2$ 分布函数。最后用两个略微偏移的 Poisson 随机秩夹住固定秩，使额外的 Poisson 波动在 $n^{1/6}$ 的边缘尺度上消失，完成从泊松化到固定秩的极限证明。

## 77.1 无粒子概率的无穷容斥式

Poisson 化 Plancherel 粒子过程 $X(\lambda)$ 的有限相关函数由离散 Bessel 核 $K_t$ 给出。对整数 $M$，事件 $\lambda_1\le M$ 等价于 $X(\lambda)\cap\{M,M+1,\ldots\}=\varnothing$，因为最右粒子的位置为 $\lambda_1-1$。先在有限位置集合 $S$ 上使用容斥：
$$
 \mathbb P_t(X\cap S=\varnothing)
 =\sum_{F\subseteq S}(-1)^{|F|}\det K_t[F,F].
$$
由正交投影的半正定性及 Hadamard 不等式，
$$
 0\le\det K_t[F,F]\le\prod_{x\in F}K_t(x,x).
$$
若 $T=\sum_{x\ge M}K_t(x,x)$ 有限，则
$$
 \sum_{\substack{F\subseteq\{M,M+1,\ldots\}\\ |F|=r}}
       |\det K_t[F,F]|\le \frac{T^r}{r!},
$$
全部绝对和至多 $e^T$。而上一章的包络保证该尾迹有限。因此可令有限位置集合递增至整条半线，由事件概率的连续性和绝对收敛，得到
$$
 \mathbb P_t(\lambda_1\le M)
 =1+\sum_{r\ge1}\frac{(-1)^r}{r!}
   \sum_{x_1,\ldots,x_r\ge M}\det(K_t(x_i,x_j))_{i,j=1}^r .
$$
这里允许位置重复，因为重复行、列使行列式为零；互异位置的每个无序集合恰有 $r!$ 个排列。此展开直接从相关函数得到，无需额外假设无穷行列式的存在。

## 77.2 核缩放下的 Fredholm 级数极限

设 $h=t^{-1/3}$，固定实数 $s$，取
$M_t=\lfloor2t+s t^{1/3}\rfloor$，从而 $h(M_t-2t)\to s$。
按照[Airy 核的缩放极限](76_bessel_turning_point_airy_kernel_and_uniform_envelope.md)，定义格点 $u_x=h(x-2t)$ 和 $k_t(u_x,u_y)=h^{-1}K_t(x,y)$。对第 $r$ 阶和式有
$$
 \sum_{x_1,\ldots,x_r\ge M_t}\det(K_t(x_i,x_j))
 =h^r\sum_{x_1,\ldots,x_r\ge M_t}
                \det(k_t(u_{x_i},u_{x_j})).
$$
格点间距为 $h$。在所有格点位于一个固定紧区间时，核局部一致趋于 $K_{\mathrm{Ai}}$，故行列式也一致趋于 Airy 核行列式，相应和式是普通 Riemann 和。

为去掉这个紧区间限制，利用前章指数包络和半正定性：对任意这样的 $r$ 个格点，
$$
 0\le\det(k_t(u_{x_i},u_{x_j}))
 \le\prod_{i=1}^r k_t(u_{x_i},u_{x_i})
 \le C^r e^{-2\sum_i u_{x_i}}.
$$
在 $t$ 足够大时，最左格点 $u_{M_t}$ 大于 $s-1$，且
$$
 h\sum_{x\ge M_t} e^{-2u_x}
    =\frac{h e^{-2u_{M_t}}}{1-e^{-2h}}
$$
有一个只依赖 $s$ 的统一有限上界。若至少一个格点坐标大于 $R$，则上述乘积估计中相应坐标的加权几何级数多一个 $e^{-2R}$ 量级，按坐标位置取并集界，固定 $r$ 的尾部随 $R\to\infty$ 一致趋零。Airy 核的同样指数包络给积分尾部也趋零。因此每个固定 $r$ 的离散和收敛到
$$
 \int_{[s,\infty)^r}\det(K_{\mathrm{Ai}}(u_i,u_j))_{i,j=1}^r
                       \,du_1\cdots du_r.
$$
还需交换 $r$ 的无穷求和与极限。前述格点指数和的统一上界给全部离散尾迹 $T_t=\sum_{x\ge M_t}K_t(x,x)$ 一致有界于某 $T(s)$。因此第 $r$ 阶项（含因子 $1/r!$）绝对值至多 $T(s)^r/r!$，这一数列可求和，足以控制高阶项。由逐阶极限与此一致尾界，最终得到
$$
 \boxed{\displaystyle
 \lim_{t\to\infty}
 \mathbb P_t\bigl((\lambda_1-2t)/t^{1/3}\le s\bigr)
 =F_2(s),}
$$
其中
$$
 F_2(s)=
 1+\sum_{r\ge1}\frac{(-1)^r}{r!}
 \int_{[s,\infty)^r}
  \det(K_{\mathrm{Ai}}(u_i,u_j))_{i,j=1}^r\,du_1\cdots du_r .
$$
右侧是 Airy 核在半线 $[s,\infty)$ 上的 Fredholm 行列式级数，常用记号 $\det(I-K_{\mathrm{Ai}})_{L^2([s,\infty))}$。这里通过直接级数定义并证明绝对收敛，所得到的 $F_2$ 正是通常称为 Tracy–Widom $F_2$ 的分布函数；本章没有使用随机矩阵定理来替代上述极限论证。

## 77.3 验证极限函数的连续性及概率边界

首先 $F_2$ 是非减、取值在 $[0,1]$ 的函数，因为它是上述分布函数逐点的极限。对每个固定阶积分作变量代换 $u_i=s+y_i$，其中 $y_i\ge0$。Airy 核连续，且在 $s$ 的任意固定紧区间上指数包络给一个一致可积的主控。故每阶积分关于 $s$ 连续；高阶项由一致的 $T(s)^r/r!$ 控制（紧区间上选共同上界），所以极限函数连续。

当 $s\to+\infty$ 时，Airy 核尾迹
$$
 T_{\mathrm{Ai}}(s)=\int_s^\infty K_{\mathrm{Ai}}(u,u)\,du
$$
趋于零（由指数包络）。Fredholm 展开的非空阶项总绝对值至多 $e^{T_{\mathrm{Ai}}(s)}-1$，故 $F_2(s)\to1$。

另一端，由 Airy 函数的积分定义，它不恒为零。确切地说，乘去实数因子 $e^{1/3-x}/(2\pi)$ 后，该积分是非零可积函数 $e^{-v^2}e^{i(v-v^3/3)}$ 的 Fourier 变换。Fourier 变换在可积函数上的单射性意味着该变换不恒为零；函数又是连续的，故存在有限区间 $[a,b]$，使 $c=\int_a^b\operatorname{Ai}(v)^2\,dv>0$。而
$$
 K_{\mathrm{Ai}}(u,u)=\int_u^\infty\operatorname{Ai}(v)^2\,dv
 \ge c\qquad(u\le a),
$$
所以 $T_{\mathrm{Ai}}(s)\to\infty$ 当 $s\to-\infty$。

要把这个发散转为分布函数的左尾界，可以先在离散模型中取任意有限点集 $S$。其占用数 $N_S$ 的方差由一点及两点相关函数给出
$$
 \operatorname{Var}(N_S)
 =\sum_{x\in S}(K_t(x,x)-K_t(x,x)^2)
    -\sum_{\substack{x,y\in S\\x\ne y}}|K_t(x,y)|^2
 \le\mathbb E N_S .
$$
因此当期望为正时，Chebyshev 不等式给
$\Pr(N_S=0)\le 1/\mathbb E N_S$。逐渐扩大有限 $S$ 到 $\{M_t,M_t+1,\ldots\}$，整个半线无点必然蕴含每个有限子集无点，故其概率至多 $1/T_t$。由第一阶 Riemann 和证明，$T_t\to T_{\mathrm{Ai}}(s)$，从而 $F_2(s)\le1/T_{\mathrm{Ai}}(s)$（分母非零时）。由尾迹发散得 $F_2(s)\to0$ 当 $s\to-\infty$。由此 $F_2$ 确为连续概率分布函数。

## 77.4 去 Poisson 化保留六分之一次幂尺度

回到固定格数 $n$ 的 Plancherel 杨图 $\lambda^{(n)}$。选任一指数 $\alpha\in(1/2,2/3)$，例如 $\alpha=7/12$。取两个与增长过程独立的 Poisson 随机时刻 $N_\pm$，其均值分别为 $\mu_\pm=n\pm n^\alpha$。由于各自方差等于其均值，
$$
 \Pr(N_+<n)+\Pr(N_->n)=O(n^{1-2\alpha})\longrightarrow0 .
$$
并且 $t_\pm=\sqrt{\mu_\pm}$ 满足
$$
 2t_\pm-2\sqrt n=O(n^{\alpha-1/2})=o(n^{1/6}),\qquad
 t_\pm^{1/3}/n^{1/6}\longrightarrow1.
$$

固定任意 $s\in\mathbb R$，取 $M_n=\lfloor2\sqrt n+s n^{1/6}\rfloor$。利用增长过程中最长行非减，有
$$
 \mathbb P_{t_+}(\lambda_1\le M_n)-\Pr(N_+<n)
 \ \le\ \Pr(\lambda_1^{(n)}\le M_n)
 \ \le\ \mathbb P_{t_-}(\lambda_1\le M_n)+\Pr(N_->n).
$$
两边 Poisson 化的参数分别趋于无穷，并且
$(M_n-2t_\pm)/t_\pm^{1/3}\to s$。前面已经证明固定阈值的 Poisson 化分布函数趋于连续的 $F_2$；对于这里的变动阈值，可用任意固定的 $s-\varepsilon,s+\varepsilon$ 夹住，再利用 $F_2$ 连续性，故两边均趋于 $F_2(s)$。夹逼得到
$$
 \boxed{\displaystyle
 \frac{\lambda_1^{(n)}-2\sqrt n}{n^{1/6}}
 \xrightarrow{\mathrm d}F_2.}
$$
由 RSK 形状分布，这也就是均匀随机排列最长递增子序列的边缘分布极限。证明的每一步依次是有限行 Gram、无穷 Bessel 投影、转折点局部极限及全局包络、Fredholm 绝对级数极限、最后利用单调增长去 Poisson 化；精细的 $n^{1/6}$ 波动不再是宏观轮廓极限定理的推测，而是由核在边缘的特定尺度极限推出。

## 习题

<div data-mb-exercise="ch77-ex01">

从有限位置集合上的容斥式出发，使用 Hadamard 不等式证明，当半线尾迹为 $T<\infty$ 时，全部 $r$ 阶行列式项的绝对和至多 $T^r/r!$。说明这一点为什么允许去除位置上界。

</div>

<div data-mb-exercise="ch77-ex02">

证明在 $u_{M_t}\to s$、格点间距 $h$ 趋零的情形中，
$$
 h\sum_{x\ge M_t}e^{-2u_x}
 \longrightarrow \frac12e^{-2s}.
$$
再说明这一估计怎样统一控制离散 Fredholm 展开的高阶尾。

</div>

<div data-mb-exercise="ch77-ex03">

利用 Airy 核的对角积分公式证明其尾迹在 $s\to-\infty$ 时发散；再用离散模型的占用数方差界解释为何 $F_2(s)\to0$。

</div>

<div data-mb-exercise="ch77-ex04">

选 $\alpha=3/5$，分别计算 Poisson 时刻错侧概率的阶、中心偏离 $|2t_\pm-2\sqrt n|$ 的阶，并验证两者对去 Poisson 化极限均可忽略。

</div>

<div data-mb-exercise="ch77-ex05">

写出固定秩最长行分布与两个 Poisson 化分布的夹逼不等式，并检查其不等号方向。说明为什么既需要 $\alpha>1/2$，又需要 $\alpha<2/3$。

</div>

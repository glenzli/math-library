# 第二百二十二章　墙长度的分数幂、从属 Markov 半群与非 Schatten 紧逼近

在花环积群的 Markov 生成算子中，群 Fourier 特征值正是适当墙长度 $\ell(g)$。我们现在研究把这一长度换成分数幂 $\ell(g)^\alpha$ 会发生什么。仅仅改变特征值显然保留平方空间上的正自伴半群，却不自动保留原代数上的完全正性。本章利用分数幂的积分表示，将指数分数长度函数写为一族截断正定函数的极限，严格证明新半群仍是正规含幺保迹完全正的。进一步确定分数生成算子、能量及谱隙，最后利用自由群位置子群的指数增长，说明这种新的逼近尽管紧且强趋于恒等，却对任何正 Schatten 指数都不属于相应算子理想。

## 222.1　分数幂的积分表示

设 $W=(\mathbb Z/2\mathbb Z)\wr F_2$，$\ell$ 是第 219 章的适当墙长度。对于 $0<\alpha<1$，定义正常数
$$
C_\alpha=\int_0^\infty (1-e^{-r})\,r^{-1-\alpha}\,dr .
$$

**命题 222.1（分数幂的正积分）。** $C_\alpha$ 有限且严格正，对所有 $s\ge0$ 有
$$
s^\alpha=C_\alpha^{-1}\int_0^\infty (1-e^{-us})\,u^{-1-\alpha}\,du.
\tag{222.1}
$$

**证明。** 对 $0<r\le1$，$1-e^{-r}\le r$，故被积函数不超过 $r^{-\alpha}$，其在零附近可积，因为 $\alpha<1$。对 $r\ge1$，被积函数不超过 $r^{-1-\alpha}$，其在无穷处可积，因为 $\alpha>0$。被积函数对正 $r$ 严格正，所以常数有限且正。对 $s>0$，置 $r=us$，积分变为 $s^\alpha C_\alpha$；对 $s=0$，被积函数恒为零，与左边一致。证毕。

在本章中记 $\nu(du)=C_\alpha^{-1}u^{-1-\alpha}\,du$；该测度在每个闭有界正区间上有限，但整体质量在零附近发散。这正是下面先进行有限截断而不是直接对指数形式交换无限积分的原因。

## 222.2　分数长度的指数正定性

由定理 219.4，$\varphi_u(g)=e^{-u\ell(g)}$ 为每个 $u>0$ 的归一化正定函数。

**定理 222.2（分数长度的衰减正定族）。** 若 $0<\alpha<1$，则对每个 $t>0$，
$$
\varphi_{t,\alpha}(g)=e^{-t\ell(g)^\alpha}
\tag{222.2}
$$
是归一化正定函数，并属于 $c_0(W)$。

**证明。** 固定 $0<\varepsilon<R<\infty$，令 $\mu_{\varepsilon,R}=\nu([\varepsilon,R])$，以及
$$
F_{\varepsilon,R}(g)=\int_\varepsilon^R\varphi_u(g)\,\nu(du).
$$
此函数正定：任取有限群指标，正定核的固定向量二次型是非负实数，其积分仍非负。并且 $F_{\varepsilon,R}(1_W)=\mu_{\varepsilon,R}$，而 $0\le F_{\varepsilon,R}(g)\le\mu_{\varepsilon,R}$。定义
$$
\psi_{\varepsilon,R}(g)=
e^{-t\mu_{\varepsilon,R}}\sum_{k=0}^\infty
\frac{t^k}{k!}F_{\varepsilon,R}(g)^k .
\tag{222.3}
$$
每个非负整数次幂为正定函数（零次幂为恒一，其他用正定核对应 Gram 向量张量积）；非负有限线性组合仍正定。级数由 $e^{t\mu_{\varepsilon,R}}$ 控制，一致收敛，而正半定矩阵锥在有限矩阵空间内闭，所以 (222.3) 仍正定。其单位值等于一。

按指数级数计算，
$$
\psi_{\varepsilon,R}(g)=
\exp\left(-t\int_\varepsilon^R(1-e^{-u\ell(g)})\,\nu(du)\right).
$$
取 $\varepsilon\downarrow0$、$R\uparrow\infty$（例如 $\varepsilon=1/n,R=n$），由非负积分的单调收敛和 (222.1)，右边逐点趋向 (222.2)。对任意有限样本，其核矩阵的逐项极限仍正半定，所以 (222.2) 为正定函数，且归一化。最后，若 $\ell(g)$ 离开有限距离球，则 $\ell(g)^\alpha$ 任意大，故 (222.2) 属于 $c_0(W)$。证毕。

此证明明确利用原半群的正定性，不能仅由分数幂后的特征值在零和一之间推出完全正性。事实上 (222.3) 可看作有限次独立复合的概率混合（指数级数权重归一化），但证明无须预先建立任何随机过程存在定理。

## 222.3　完全正分数半群的生成和谱隙

令 $N=L(W)$，$L$ 为 (220.9) 的正自伴算子。对 $\alpha>0$ 定义正自伴幂 $L^\alpha$，其迹平方空间的对角特征值为 $\ell(g)^\alpha$。

**推论 222.3（从属正规 Markov 半群）。** 对 $0<\alpha<1$ 和 $t>0$，在 $N$ 上存在含幺保迹正规完全正映射 $\Phi_{t,\alpha}$，满足
$$
\Phi_{t,\alpha}(\lambda_g)
=e^{-t\ell(g)^\alpha}\lambda_g .
\tag{222.4}
$$
它们的迹平方空间延拓为紧自伴收缩半群 $K_{t,\alpha}=e^{-tL^\alpha}$。当 $t\downarrow0$ 时强趋向恒等。

**证明。** 对定理 222.2 的正定函数，按推论 219.5 的方法，以核 $\varphi_{t,\alpha}(gh^{-1})$ 进行 Gram 等距压缩，得到正规含幺保迹完全正映射 (222.4)。其平方空间延拓在群酉元标准正交基上具有指定的实非负特征值。因此由谱演算它等于 $e^{-tL^\alpha}$，自伴、收缩，指数乘法给半群关系。由 $c_0$ 性，任意正阈值以上仅有限个特征值，故可用有限秩截断作范数逼近，得到紧性。对固定的群字特征值趋一，结合一致有界性及平方可和系数的控制收敛，即得强趋恒等。证毕。

**命题 222.4（生成算子与分数能量定义域）。** 在群 Fourier 系数 $(c_g)$ 下，
$$
\begin{aligned}
\operatorname{Dom}(L^\alpha)&=\left\{\xi:\sum_g\ell(g)^{2\alpha}|c_g|^2<\infty\right\},\\
\mathcal E_\alpha(\xi)&=\sum_g\ell(g)^\alpha|c_g|^2,\qquad
\operatorname{Dom}(\mathcal E_\alpha)=\left\{\xi:\mathcal E_\alpha(\xi)<\infty\right\}.
\end{aligned}
\tag{222.5}
$$
$\mathcal E_\alpha$ 是完全 Dirichlet 形式，且对定义域中的 $\xi$，
$$
\|\xi-P_0\xi\|_2^2\le\mathcal E_\alpha(\xi),\qquad
\|K_{t,\alpha}-P_0\|=e^{-t}.
\tag{222.6}
$$
这里 $P_0$ 为标量投影，两条估计的常数均精确。

**证明。** 由于 $L^\alpha$ 是对应特征值的自伴对角算子，定义域由将系数乘以 $\ell^\alpha$ 后仍平方可和刻画；其平方根的范数平方正是 $\mathcal E_\alpha$。形式闭性来自带权范数空间的完备性（等价于平方根为闭算子）。与定理 221.1 同一标量计算，短时能量
$$
\frac1t\langle\xi,(I-K_{t,\alpha})\xi\rangle_2
=\sum_g\frac{1-e^{-t\ell(g)^\alpha}}{t}|c_g|^2
$$
随 $t$ 下降单调趋至 $\mathcal E_\alpha$。推论 222.3 给每个短时映射为保迹含幺完全正且平方自伴。由引理 221.3、推论 221.4 的非负谱划分权重比较，短时能量对自伴变量的 Markov 收缩函数不增；通过有界谱裁剪、固定 $t$ 的平方连续性、再取能量单调极限，得到闭分数形式的收缩律。同样在每个矩阵放大中，逐项映射保迹含幺完全正、平方自伴，放大能量由同样的短时极限给出，故完全 Dirichlet 性成立（详见定理 221.5 的相同论证）。

非单位群元素的长度 $\ell(g)\ge1$，故 $\ell(g)^\alpha\ge1$，得到第一不等式。单灯翻转元素 $s=(\{e\},e)$ 的长度为一，其群酉元同时在两边取等号。$K_{t,\alpha}-P_0$ 的非单位群坐标特征值为 $e^{-t\ell(g)^\alpha}$，最大值恰在该 $s$ 上达到 $e^{-t}$，故最后的等式成立。证毕。

在 $0<\alpha<\beta\le1$ 时，因非零长度至少一，$\ell^\alpha\le\ell^\beta$，较小幂次的能量定义域包含较大幂次的能量定义域。对位置越来越远的群元素，这种包含通常真严格，而不只是两个名字的变化。

## 222.4　紧性不推出任何有限阶 Schatten 性

对 Hilbert 空间上的紧算子 $T$，其奇异值序列为 $(s_j(T))$。当 $p>0$ 且 $\sum_j s_j(T)^p<\infty$ 时，称 $T$ 属于 Schatten 类 $\mathcal S_p$（$p<1$ 时仍可按这个求和条件定义）。若 $T$ 为正紧对角算子，奇异值就是带重数的非负特征值（按大小排序）。

**定理 222.5（分数半群不属于任意有限阶 Schatten 类）。** 对任意 $t>0,\ 0<\alpha<1,\ p>0$，
$$
\sum_{g\in W}e^{-pt\ell(g)^\alpha}=+\infty.
\tag{222.7}
$$
故 $K_{t,\alpha}$ 尽管紧，但不属于任何 $\mathcal S_p$。

**证明。** 只考虑无灯位置群元素 $g=(\varnothing,h)$，$h\in F_2$。由 (219.2) $\ell(g)=2|h|$，其中 $|h|$ 为自由群词长。词长恰为 $n\ge1$ 的约化字，其首字母有四种选择，此后每步排除立即逆字母后有三种选择，因此有 $4\cdot3^{n-1}$ 个。于是 (222.7) 的左边至少为
$$
\sum_{n=1}^\infty 4\cdot3^{n-1}
\exp\big(-pt(2n)^\alpha\big).
$$
该级数的第 $n$ 项的对数为 $\log4+(n-1)\log3-pt(2n)^\alpha$，随 $n\to\infty$ 趋正无穷，因为 $n^\alpha/n\to0$。因此各项甚至不趋零，级数发散。$K_{t,\alpha}$ 是正紧对角算子，按 Schatten 定义其 $p$ 次奇异值求和正是 (222.7)，结论成立。证毕。

这说明一种由适当长度产生的 Haagerup 紧逼近，在减慢高能量特征值的衰减后，仍能保持完全正性、谱隙和强收敛，却可能失去全部有限阶 Schatten 性质。下一章进一步精确求出原来的一阶墙长度半群在哪些时间参数下才为迹类。

## 习题

[查看本章题解](SOLUTIONS.md#第二百二十二章)

<div data-mb-exercise="ch222-ex01">

**练习 222.1（分数幂的截断积分）。** 对固定 $s>0$，证明 (222.1) 中去掉 $u\in(0,\varepsilon)$ 和 $u\in(R,\infty)$ 所造成的误差之和不超过
$$
C_\alpha^{-1}\left(\frac{s\varepsilon^{1-\alpha}}{1-\alpha}+\frac{R^{-\alpha}}{\alpha}\right).
$$

</div>

<div data-mb-exercise="ch222-ex02">

**练习 222.2（分数乘子的谱值）。** $\alpha=1/2$，取单灯翻转 $s=(\{e\},e)$ 及无灯位置 $q=(\varnothing,a^2)$。若 $x=2\lambda_s+3\lambda_q$，求 $\Phi_{t,1/2}(x)$ 及 $\mathcal E_{1/2}(x)$。

</div>

<div data-mb-exercise="ch222-ex03">

**练习 222.3（算子定义域的严格包含）。** 取 $g_n=(\varnothing,a^n)$，令 Fourier 系数 $c_{g_n}=n^{-3/2}$，其余为零。证明 $\xi\in\operatorname{Dom}(L^{1/2})$，但 $\xi\notin\operatorname{Dom}(L)$。

</div>

<div data-mb-exercise="ch222-ex04">

**练习 222.4（分数谱隙）。** 对任意 $0<\alpha<1$，令 $x=1+4\lambda_s$，其中 $s$ 是单位处单灯翻转。计算 $\mathcal E_\alpha(x)$ 以及 $\|K_{t,\alpha}x-P_0x\|_2$。

</div>

<div data-mb-exercise="ch222-ex05">

**练习 222.5（指数增长与分数衰减）。** 对 $t>0$，说明 $4\cdot3^{n-1}e^{-t\sqrt{2n}}$ 随 $n\to\infty$ 的极限为何是无穷大。由此对 $\alpha=1/2$ 排除迹类性。

</div>

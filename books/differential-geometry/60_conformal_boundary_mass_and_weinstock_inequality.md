# 第六十章　保角边界质量与 Weinstock 不等式

上一章建立了体积固定时的球形 Steklov 极值定理。本章研究平面区域在固定边界质量下的第一正 Steklov 特征值。实维数为二时，Dirichlet 能量在保角映射下不变，因此可将内部问题转移到圆盘，并以推前边界测度表述全部边界信息。通过圆盘自同构实现边界坐标的零均值约束，最终得到 Weinstock 不等式及等号条件。

## 60.1 保角能量不变性与边界测度推前

设 $D\subset\mathbb R^2$ 为有界单连通域，边界为光滑简单闭曲线。内部度量及能量采用无权 Euclidean 规范；给定光滑严格正的边界密度 $\varrho:\partial D\to(0,\infty)$，记 $d\tau=\varrho\,ds$、$\mathcal L=\tau(\partial D)$。此处的密度 $\varrho$ 仅作用于边界，不同于第五十四章中同时改变内部方程的权重 $e^{-f}$。

用 $d\tau$ 代替 (54.4) 的边界测度而保留普通 Dirichlet 能量，定义首个正特征值 $\sigma_1(D,\varrho)$：
$$
 \sigma_1(D,\varrho)=
 \min_{\substack{0\ne z\in H^{1/2}(\partial D)\\ \int_{\partial D}z\,d\tau=0}}
      \frac{\int_D|\nabla U_z|^2\,dx}{\int_{\partial D}z^2\,d\tau},
 \tag{60.1}
$$
其中 $U_z$ 是通常的调和延拓。第五十四章的存在性与紧算子论证仍成立：$d\tau$ 和 $ds$ 的 $L^2$ 范数等价，故 Hilbert 型与紧嵌入不变。弱 Neumann 边值为 $\sigma\varrho z$；乘以光滑 $\varrho$ 保持边界 Sobolev 阶数，故其正则性迭代也一样。相应经典方程为 $\Delta U_z=0$、$\partial_\nu U_z=\sigma\varrho z$。

以边界密度 $d\tau$ 表示对偶配对时，能量型不变；换回普通弧长测度才能将 Neumann 数据写为 $\sigma\varrho z$。因此不能把内部加权 Laplace 算子的漂移项加入这个问题。

若 $F:\overline D\to\overline{\mathbb D}$ 是光滑保角微分同胚（$\mathbb D$ 是单位圆盘，$F$ 在内部保向），对于任意光滑函数 $h$，
$$
 \int_D|\nabla(h\circ F)|^2\,dx=\int_{\mathbb D}|\nabla h|^2\,dx .
 \tag{60.2}
$$
由于 $dF$ 为旋转与尺度因子 $|F'|$ 的乘积，梯度平方乘 $|F'|^2$，恰为面积变换的 Jacobian 因子。该不变性依赖于实维数为二。由光滑函数的稠密性及微分同胚与其逆的有界导数，(60.2) 也适用于 $H^1$，因此具有指定迹的能量极小者在映射下仍为相应的能量极小者。令 $\widetilde\tau=F_*\tau$（即 $\int h\,d\widetilde\tau=\int h\circ F\,d\tau$），则边界平均与 Rayleigh 商的分母不变。由此将内部问题化为标准圆盘上的问题，域及边界密度的信息汇集于推前边界测度。

所用保角图的存在来自 Riemann 映射定理和光滑边界的 Kellogg–Warschawski 定理，见[来源说明](SOURCES.md#第六十与六十一章)。对上述 $D$，它们给出一个保角图 $\Phi:D\to\mathbb D$，在闭包上为光滑微分同胚。本章不重证这个存在性结论；以下调整圆盘坐标和谱估计则在正文给出。

## 60.2 圆盘自同构与边界测度的平衡

令 $\mu$ 为单位圆上的任一非零有限无原子正测度。对 $a\in\mathbb D$ 定义
$$
 m_a(z)=\frac{z-a}{1-\overline a z},\qquad
 B(a)=\frac1{\mu(S^1)}\int_{S^1}m_a(\zeta)\,d\mu(\zeta).
$$
分母 $1-\overline a z$ 在闭盘上不为零。由
$$
 |1-\overline a z|^2-|z-a|^2=(1-|a|^2)(1-|z|^2)
$$
可见 $m_a$ 保持圆盘与边界，逆为 $m_{-a}$。对 $|\eta|=1$，当 $a\to\eta$，除 $\zeta=\eta$ 外，$m_a(\zeta)\to-\eta$；而圆周上 $|m_a(\zeta)|=1$。因为单点质量为零，支配收敛给出 $B$ 连续延到闭盘且 $B(\eta)=-\eta$。若 $B$ 在盘内没有零点，则 $a\mapsto-B(a)/|B(a)|$ 是闭盘到圆周的连续回缩，即在圆周为恒等映射。这样的映射不存在：其负值是闭盘到自身的连续映射，却没有不动点，与 Brouwer 不动点定理矛盾（参见[来源说明](SOURCES.md#第六十与六十一章)）。于是至少有一个 $a\in\mathbb D$ 满足 $B(a)=0$。

在开盘内，参数趋于任一点时也可直接用圆周模长为一及逐点连续性应用支配收敛，故连续延拓在整个闭盘上成立。若回缩 $r$ 存在，连续映射 $a\mapsto-r(a)$ 的不动点必须在圆周，那里 $r(a)=a$，从而要求 $a=-a$，矛盾。

对 $\mu=\Phi_*\tau$ 应用上述结论，取 $F=m_a\circ\Phi$。映射 $F$ 的两个坐标函数的边界平均相对于 $d\tau$ 同时为零。这一构造并不要求原边界密度均匀。

## 60.3 Weinstock 不等式及等号刻画

**定理。** 对第 60.1 节的 $D,\varrho$，有
$$
 \boxed{\sigma_1(D,\varrho)\,\mathcal L\le 2\pi.}
 \tag{60.3}
$$
等号成立当且仅当存在光滑保角图 $F:\overline D\to\overline{\mathbb D}$ 与常数 $c>0$ 使 $\varrho=c|F'|$ 在 $\partial D$ 上成立。特别地，当 $\varrho=1$ 时，(60.3) 是固定周长的 Weinstock 不等式，等号恰为圆盘。

**证明。** 令 $u_1,u_2$ 为上述平衡图 $F$ 的实部、虚部。它们分别是圆盘坐标的拉回，由于圆盘坐标函数调和，且 (60.2) 保持同迹能量极小者，故二者调和，Dirichlet 能量各为 $\pi$。因为边界平均为零，逐个代入 (60.1) 再相加，得到
$$
 \sigma_1(D,\varrho)\int_{\partial D}(u_1^2+u_2^2)\,d\tau\le 2\pi .
$$
边界上 $|F|=1$，左边就是 $\sigma_1\mathcal L$。若取等，则两项都取得各自 Rayleigh 下界，都是首个正特征值的特征函数。因此边界上 $dF(\nu)=\sigma_1\varrho F$，其中 $\nu$ 为外单位法向；取长度得 $|F'|=\sigma_1\varrho$。这便给出所需 $c=1/\sigma_1$。反之，若此密度关系存在，$F$ 将测度推到圆周上恒为 $c$ 的密度，而 (60.2) 保持能量。由第五十四章的圆盘谱，此时 $\sigma_1=1/c$、$\mathcal L=2\pi c$，确取等。

在取等情形，两个试探函数的迹都非零（圆盘边界坐标在对应正密度下不恒为零），其零均值 Rayleigh 商各自达到最小值。由变分特征方程可得经典的法向条件，无需假设第一特征值单重。反方向的推前关系来自 $ds_{\partial\mathbb D}=|F'|\,ds$，故密度关系确实使推前测度为 $c\,ds_{\partial\mathbb D}$。

若 $\varrho=1$，等号意味着 $|F'|$ 在边界恒定。$F'$ 不为零，故 $\log|F'|$ 谐和且连续至边界；它减去边界常数后是零迹调和函数，由零迹唯一性在内部也常值。由 $\Delta |F'|^2=4|F''|^2$ 得 $F''=0$，所以 $F$ 是复仿射相似，原区域为圆盘。圆盘显然满足等号；例如半径 $R$ 时 $\sigma_1=1/R$ 且周长 $2\pi R$。

允许边界密度变化时，实现等号的保角映射不必为相似变换。例如由单位盘的 $m_a$ 诱导的密度 $(1-|a|^2)/|1-\overline a\zeta|^2$，当 $a\ne0$ 时不是常数，但相应边值问题的能量与边界范数等价于普通单位盘的相应问题。对于非单连通域，不能用一个圆盘完成 (60.2) 的参数化；下一章直接计算圆环上的谱以考察单连通性假设的作用。

## 习题

<div data-mb-exercise="ch60-ex01">

**练习 60.1。** 对任一带非空光滑边界的紧连通黎曼曲面 $(M,g)$ 及光滑函数 $\omega$，将度量改为 $g'=e^{2\omega}g$。证明普通调和延拓的内部能量不变，并说明在原度量 $g$ 下应采用什么边界密度才能得到新度量的 Steklov 谱。

</div>

<div data-mb-exercise="ch60-ex02">

**练习 60.2。** 在半径 $R$ 的 Euclidean 圆盘上，边界密度取常数 $c>0$。从有齐次调和延拓的圆周模式求全部特征值、正值的重数和 $\sigma_1\mathcal L$。

</div>

<div data-mb-exercise="ch60-ex03">

**练习 60.3。** 在单位圆盘上令 $\varrho(\zeta)=|m_a'(\zeta)|$，其中 $a$ 为任意盘内点。计算密度的表达式及总边界质量，再利用保角变换确定其全部特征值，而不只确定首值。

</div>

<div data-mb-exercise="ch60-ex04">

**练习 60.4。** 在单位盘上令 $\varrho(e^{i\theta})=1+\epsilon\cos2\theta$，$0<|\epsilon|<1$。验证普通坐标的边界平均已经为零，并用它们证明 $\sigma_1\le(1+|\epsilon|/2)^{-1}$。比较 (60.3) 的上界。

</div>

<div data-mb-exercise="ch60-ex05">

**练习 60.5。** 设单位圆上有一个点质量占正测度总质量的比例 $p>1/2$。此时是否还能找到使 $m_a$ 边界平均为零的盘内参数 $a$？说明这和第 60.2 节的结论没有矛盾。

</div>

[查看本章题解](SOLUTIONS.md#第六十章)

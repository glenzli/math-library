# 第十二章　同时比较与射影线的谱高度

同一个有限处上，如果每个张量都可以单独选择使自己获益最大的局部泛函，
它们的损失就不能在乘积和和式中当作同一测量来计算。同样，一组 $p$ 的幂倍
频率若读取同一个输入，各频率单独算出的局部贡献也不能简单相加。
这两种同时性在十二月后续的原稿中被放到中心。

## 12.1 同一处律、同一尺度族

在第十章中，$\lambda$ 是系数大小的权重。假定已取定一个尺度一的有限处泛函
$P_1$，在同一处定义

$$
P_\lambda(T;x)=\lambda P_1(T;x/\lambda).
$$

这里 $x$ 是全部指标的位置列表。移动一条腿时，原空间的距离先除以 $\lambda$，
局部价格再乘以 $\lambda$，所以单位长度的移动代价不变。标量在任何布置中没有
位置代价，其值变为 $\lambda\ln|c|_v$。直和尺度亦由
$\lambda W(S/\lambda)=W(S)$ 恢复。因此这不是为不同 $\lambda$
分别挑泛函，而是一条由单一 $P_1$ 确定的连续轨道。

**定理 12.1（同时阿代尔比较）。** 存在定义于 $\overline{\mathbb Q}$ 的几何
泛函 $H$，且对每个有理素数 $p$ 有一套 $(v,P_1)$ 的概率律。限制到任意数域
$K$ 后，处 $w\mid p$ 的概率为 $[K_w:\mathbb Q_p]/[K:\mathbb Q]$。
对任一非零整张量 $T$，在测度支集上有 $P_\lambda(T)\le H(T)$，并且

$$
\sum_p\mathbb E_p[H(T)-P_\lambda(T)]\le \lambda h_\infty^{\mathrm{arch}}(T),
\qquad
h_\infty^{\mathrm{arch}}(T)
=\frac1{[K:\mathbb Q]}\sum_{\sigma:K\hookrightarrow\mathbb C}
   \ln\|\sigma T\|_F .
$$

同一律用于所有 $T$ 和 $\lambda>0$。这里 $h_\infty^{\mathrm{arch}}$ 是无限处
Frobenius 对数范数的平均，与第八章的射影最大范数高度 $h_\infty$ 记号有别。

**证明（从比较律到同时律）。** 在每个有限的全虚数域取第十章尺度一的定理。
整张量在有限处 $F_v(T)\le1$，故亏损非负。用产品不等式加上无限处的上界，
得到有限处亏损总和不超过无限处平均范数。只保留每个 $p$ 上面的条件分布，
以第八章的局部权重混合，就得到所需的处投影。

将这些条件写成有限约束。约束涉及有限张量、有限位置集和有限多个素数，
都可先放进一个包含其系数的全虚子域。处的权重在扩域后按局部次数相加恢复原
权重。由第三章的输运和范围估计，各张量的非零局部评价在固定坐标中有闭有界
区间约束。把各处的逆极限和这些区间作积，对概率测度取弱星紧性。有限处和的上界
是闭条件，局部公式在限制后成立。有限交性质给出固定 $H$ 与所有素数共同的
概率律。无限素数和由非负性取有限部分和的上确界。最后对 $x/\lambda$ 用尺度
一的结果，再乘以 $\lambda$。$H$ 的齐次性、$\mathcal P$ 的移动界和第十章的
连续性给出公式及尺度连续性。证毕。

紧性论证使用的值域、局部律限制与可测结构见原稿第一节的同时比较定理。
关键算例是整数矩阵。设其非零 Smith 因子为 $d_1,\ldots,d_r$，两点距离为 $1$。
则 $H=\ln r$，$P_\lambda=\ln\sum_i |d_i|_p^\lambda$。
在一般位置处，不能将这类简化公式逐张量代进所有局部测量。同时比较给出的恰是
可先在同一个 $P_1$ 中组合张量再取期望的权利。
[Simultaneous adelic comparison，第 1 节](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)

若输入为多项式张量 $T(X)$，选择各变量的实权重，可用最低权重的单项式得到
分次变形。每个处能删除满足其局部预算的那些项，然后比较剩余张量。不同处的
删除集合不同，需要用近似于局部指示函数的全局标量把删除项合并。第九章的局部
校正提供基本机制。这里原稿的 Newton 截面定理另外规定删除顺序。若一个预算
只作用在整组系数上，就要先处理整组，后面对交叠部分只处理尚未删除的项。
否则会对已经失去其组结构的剩余式使用原预算。该定理给后面的共同输入比较
提供多项式形式的高度界。

## 12.2 从普通接触到一阶射影系数

令 $E/\mathbb Q$ 为有限 Galois 扩张，$x\in E\setminus\mathbb Q$。本章用自然
对数，$\nu_v=-\ln|\cdot|_v$，所以在 $v\mid p$ 有 $\nu_v(p)=\ln p$。
取 $t_v=x$ 或 $1/x$ 中的局部整元，并令 $c_v=|\nu_v(x)|$。
在 Fontaine 环 $A_{\rm inf}=W(\mathcal O_{\mathbb C_p^\flat})$ 中选择
乘法提升 $\langle t\rangle$，评价 $\theta$ 把它送到 $t$，其核由
$\xi=p-\langle p\rangle$ 生成。将代数提升 $\widetilde t$ 在
$A_{\rm inf}[1/p]/(\xi^2)$ 中与 $\langle t\rangle$ 比较，记

$$
\partial t=\theta\big((\widetilde t-\langle t\rangle)/\xi\big),\qquad
d_v=\min\{c_v,\nu_v(\partial t_v)\}.
$$

取 $\nu_v(0)=+\infty$。这里 $\widetilde t$ 是最小多项式在指定评价上的一阶根。
简单根的一阶提升唯一性由线性解出修正项给出。提升与截断的独立性使用原稿
§2.2 对 Fontaine 评价的引理。$d_v$ 是第二层所见的接触，允许为负。

**命题 12.2（局部算例）。** 在不分歧处，当 $t_v=p^m u$、$u$ 为单位，若
$m>0$ 且 $\partial u$ 整，则
$d_v=(m-1)\ln p$ 对 $p\nmid m$ 成立，而 $d_v=m\ln p$ 对 $p\mid m$ 成立。
若 $p$ 为奇数且 $t_v^2=p$，则 $d_v=-\tfrac12\ln p$。

**证明。** 与乘法提升作一次差商，满足
$\partial(p^m u)=mp^{m-1}u+p^m\partial u$，因为 $\partial p=1$。
若 $p\nmid m$，首项的赋值为 $(m-1)\ln p$，严格小于第二项。若 $p\mid m$，
两项赋值均不低于 $m\ln p$，再与 $c_v=m\ln p$ 取最小。对分歧例，择
$\langle p\rangle=\langle t_v\rangle^2$，则
$(\widetilde t_v-\langle t_v\rangle)(\widetilde t_v+\langle t_v\rangle)=\xi$。
取差商的评价得 $1/(2t_v)$，赋值为 $-\tfrac12\ln p$。证毕。

## 12.3 一次试验看见一个区间

考虑固定 $c\ge0,d\le c$。射影线比较在一阶时给出的孤立读数为
$I_1(x)=\min\{x/2,c-x/2\}$，在二阶时为 $I_2(x)=\min\{x,d,2c-x\}$，
其中 $x=uw$，$u$ 是频率而 $w\ge0$ 是该处的权。一个权需要对整个频段
有效。区间 $[1,T]$ 的频率平均用 $du/u^2$，而不是均匀时间平均。

**命题 12.3（两层的区间最优）。** 对 $T>1$，

$$
\max_{w\ge0}\frac{\int_1^T I_2(uw)\,du/u^2}{1-1/T}
= d-\frac{(\sqrt{T d_+}-\sqrt{2c-d})_+^2}{T-1}
= b_T(c,d).
$$

**证明。** 若 $d\le0$，$w=0$ 给出恒等于 $d$ 的读数，已经最优。若 $d>0$，
令 $e=2c-d\ge d$。读数与 $d$ 的差为
$(d-uw)_+ +(uw-e)_+$。若 $Td\le e$，可取 $d\le w\le e/T$，两项都为零。
若 $Td>e$，在 $e/T<w<d$ 时积分此差，结果是

$$
d+ e/T-2w+w\ln(Tw^2/(de)).
$$

对 $w$ 的导数为 $\ln(Tw^2/(de))$，故该区间内的最优权是
$w_*=\sqrt{de/T}$。这也是全局最优，因为未积分前的两个正部函数关于 $w$
凸，积分后仍凸。代入并除以 $1-1/T$ 即得式中扣除项。证毕。

## 12.4 联合频率与全局高度

孤立的折线公式不足以描述同一处的几层检验。把频率写为 $z=p^s u$，其中
$1\le u<p$。同一 $u$ 对应一组共同输入。令
$\theta_s=\theta\varphi^s$，其中 $\varphi$ 为 Witt Frobenius，
$\xi_s=\varphi^{-s}\xi$。在第 $s$ 槽，读数取模 $\xi_s^{a_s}$。
输入格是在有理旗基 $\alpha_v,\beta_v$ 上给两坐标分别施加
$+uw_v/2,-uw_v/2$ 的估值移位所确定的共同格。槽的标记点行在当地取原始
代表 $\lambda_s$，用代数提升。每读一层，先限制到此前所有读数的核，然后读
$\theta_s(\lambda_s y/\xi_s^j)$，其中除以 $\xi_s^j$ 利用同槽以前各层已为零。
令 $m_{s,j}(u)$ 为该读数的非零最小赋值。原稿证明对有理移位可用其局部
格定义，对实移位取连续延拓。于是合并贡献为

$$
\begin{aligned}
D_v^0&=\int_1^p\sum_s p^{-s}\sum_{j<a_s}m_{s,j}(u)\,\frac{du}{u^2},\\
C_p^0(a)&=(\ln p)\sum_{k\ge1}\int_0^\infty a(z)a(z/p^k)\,\frac{dz}{z^2},\\
G_v&=D_v^0-\tfrac12 C_p^0(a).
\end{aligned}
$$

$p^{-s}$ 来自换元 $d(p^s u)/(p^s u)^2=p^{-s}du/u^2$。中间的重叠项对
共用标量输入的接触进行扣减，因此 $G_v$ 并非各孤立试验的独立收益之和。

**外部输入（绝对谱高度）。** 设有限 Galois 扩张 $E/\mathbb Q$，共同无穷度量
由 $L\in\mathrm{SL}_2(\mathbb R)$ 给定。取紧支集的非负整数阶数阶梯函数
$a(u)$ 和代数标记点 $P(u)$、有限支集的处权 $w_v$，每个有理旗由
$\mathrm{GL}_2(\mathbb Z)$ 的首行 $\alpha_v$ 表示。给每条目标旗加质量
$n_v w_v$，把频率的 $a(u)du/u^2$ 均分到标记点的 Galois 轨道。要求任一点
总质量不超过全质量一半。原稿的绝对谱高度定理给

$$
\sum_v n_v\bigl(G_v-w_v h(\alpha_v)\bigr)
\le \int a(u)h(P(u))\,\frac{du}{u^2}
      +\tfrac12\bigl(C_P(a)+D_P(a)\bigr).
$$

$h$ 为共同度量下的射影高度，$C_P,D_P$ 是原稿 §2 中定义的同频、反射二次型。
在倒频率 $s=1/u$ 中，非对角核分别为 $1/|s-s'|$ 与 $1/(s+s')$。
同频号依标记是否相同，反射号依两个标记是否被所有复共轭对应。精确的对角项
与符号见原式 (2.4) 附近的定义。证明由局部逐层读取、乘法树校准、滤过体积
比较及对称幂转移构成。输入的稳定性条件支持在行列式为一的无限度量间最优化。
在标记全部非有理时，原稿进一步用截断的旗高度解除此条件。
[Absolute spectral height inequalities on the projective line，§§2–3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)

二阶的单区间输入给出可直接辨认的特例。以标准 Euclidean 度量，令
$h_2(x)=h([1:x])$，后续原稿定理 1.1 在坐标两旗的设置下得到
$\sum_v n_v b_2(c_v,d_v)<2h_2(x)-0.8588$，若 $x$ 全实则另有
$\sum_v n_v b_3(c_v,d_v)<2h_2(x)-1.3753$。
命题 12.3 给出其中的局部最优函数。常数来自无限处的二次型计算与对应的
全局优化。二次型在细分区间时的稳定性可以从倒频率看出。
取 $F(t)=t\ln t$、$F(0)=0$。将相邻两段长度记为 $b,c$，则

$$
F(b+c)-F(b)-F(c)=\int_0^b\!\int_0^c\frac{dx\,dy}{x+y}.
$$

对 $x,y>0$ 积分两次给出等式，接触点的奇性可积。此增量正好等于细分新增的
同频交叉积分，因此当两段的标记相同且阶数相等时，原来的对角变化与该交叉项
抵消。这解释了为何定理靠的是区间上的高度和接触，而不是任意离散等宽网格。

## 习题

<div data-mb-exercise="spectral-height-weight">

**习题 12.1。** 令 $c=2,d=1,T=3$。命题 12.3 的最优 $w$ 是什么？
若改为 $T=4$，计算 $b_T(c,d)$ 并判断该值是否严格小于 $d$。

</div>

<div data-mb-exercise="spectral-height-scalar">

**习题 12.2。** 以非零代数整数 $c$ 为单一标量张量，用乘积公式证明定理
12.1 的高度预算取等。为什么这个计算不需要选择谱点？

</div>

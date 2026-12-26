# 第一章　过去的噪声怎样继续影响现在

直接积分白噪声得到布朗运动，每段新时间带来的变化只取决于该段噪声。若每个过去时刻的噪声在以后还带着随年龄变化的权重，到一个新时刻时，旧噪声也会改变当前读数。我们先让权重只依赖两时刻的间隔，再从同一条布朗路径算出相关性、可积的临界指数和时间变化的尺度。

## 1.1 从确定性权重到随机卷积

设 $T>0$，$(\Omega,\mathcal F,(\mathcal F_t)_{0\leq t\leq T},\mathbb P)$ 是完备过滤概率空间，过滤满足通常条件。固定相对于该过滤的实标准布朗运动 $W$，并记 $\|Y\|_{2,\Omega}=(\mathbb E|Y|^2)^{1/2}$。本册使用以下 Itô 积分性质。

**外部输入（Itô 等距）。** 如果 $H$ 是可预测过程且 $\mathbb E\int_0^T|H_s|^2\,ds<\infty$，则 $\int_0^t H_s\,dW_s$ 是平方可积的 $\mathcal F_t$ 可测随机变量，关于被积过程线性，具有零均值，并满足

$$
\mathbb E\left|\int_0^t H_s\,dW_s\right|^2=\mathbb E\int_0^t|H_s|^2\,ds.
$$

这里可预测指关于由 $\{0\}\times A$（$A\in\mathcal F_0$）及 $(a,b]\times A$（$0\le a<b\le T$、$A\in\mathcal F_a$）生成的 $\sigma$ 代数可测。Itô 等距先在这些阶梯过程上由独立增量计算，再延拓到相应的平方可积空间。[MIT 随机积分讲义](https://ocw.mit.edu/courses/18-642-topics-in-mathematics-with-applications-in-finance-fall-2024/mit18_642_f24_lec19_1.pdf#page=49)

取确定性核 $k\in L^2(0,T)$ 的 Borel 代表，在 $(0,T)$ 外延为零。定义它的**随机 Volterra 卷积**

$$
Z_t=\int_0^t k(t-s)\,dW_s,\qquad 0\le t\le T.
$$

第一个变量是读数时刻，第二个变量是噪声进入的时刻。积分在每个固定 $t$ 都有定义，因为 $\int_0^t|k(t-s)|^2\,ds\leq\|k\|_{L^2(0,T)}^2$。核的代表只在 Lebesgue 零测集上变化时，积分的 $L^2(\Omega)$ 元素不变。

<a id="volterra-covariance"></a>

**命题 1.1（两个时刻共享同一段噪声）。** $Z$ 是中心高斯过程，且

$$
\mathbb E[Z_t Z_u]=\int_0^{t\wedge u} k(t-s)k(u-s)\,ds .
$$

**证明。** 将被积函数延到整个 $[0,T]$，在各自终止时刻以后取零。用等距的极化恒等式得到两个确定性积分的协方差。对确定性阶梯函数，积分是独立布朗增量的有限线性组合，故为中心高斯变量。用阶梯函数在 $L^2(0,T)$ 中逼近任一确定性被积函数，则其随机积分在 $L^2(\Omega)$ 中收敛。特征函数收敛，与阶梯积分的高斯特征函数公式一起表明极限也是中心高斯变量，方差由等距给出。对任意有限个 $Z_t$ 的任意实线性组合重复此步骤，得到有限维联合高斯性。$\square$

当 $k=1$ 时，$Z_t=W_t$，公式给出协方差 $t\wedge u$。若 $k(r)$ 随 $r$ 改变，时刻 $t+h$ 和 $t$ 对同一段 $[0,t]$ 的噪声施加不同的权重。下一节计算这种变化有多大。

<a id="power-kernel-increment"></a>

## 1.2 对角附近的幂次权重

固定 $0<\alpha<1/2$，在 $0<r\le T$ 上取 $k(r)=r^{-\alpha}$，并记 $\beta=1/2-\alpha>0$。由等距，

$$
\mathbb E|Z_t|^2=\int_0^t r^{-2\alpha}\,dr
=\frac{t^{1-2\alpha}}{1-2\alpha}.
$$

**定理 1.2（增量的均方尺度）。** 对 $0\le t<t+h\le T$，有

$$
\frac{h^{1-2\alpha}}{1-2\alpha}
\leq \mathbb E|Z_{t+h}-Z_t|^2
\leq C_\alpha h^{1-2\alpha},
$$

其中

$$
C_\alpha=\frac{1}{1-2\alpha}
+\int_0^\infty\bigl((v+1)^{-\alpha}-v^{-\alpha}\bigr)^2\,dv<\infty .
$$

**证明。** 在 $[0,t]$ 上，两次读数的差使用核的差。在 $(t,t+h]$ 上，只有后一读数使用这段噪声。两段时间不相交，等距给出

$$
\mathbb E|Z_{t+h}-Z_t|^2
=\int_0^t\bigl((r+h)^{-\alpha}-r^{-\alpha}\bigr)^2\,dr
+\int_0^h r^{-2\alpha}\,dr .
$$

最后一项就是下界。第一项换 $r=hv$，得到 $h^{1-2\alpha}$ 乘上到 $t/h$ 的积分。在 $0<v\le1$，被积函数至多 $v^{-2\alpha}$。在 $v\ge1$，中值定理给出差的绝对值至多 $\alpha v^{-\alpha-1}$。两项各自在相应积分区间可积，故用到无穷的积分便得到所需上界。$\square$

这个模型的增量与旧读数确实相关。若 $t,h>0$，直接用协方差公式计算

$$
\mathbb E[(Z_{t+h}-Z_t)Z_t]
=\int_0^t\bigl((r+h)^{-\alpha}-r^{-\alpha}\bigr)r^{-\alpha}\,dr<0 .
$$

被积函数在 $r>0$ 时严格为负，且绝对值至多 $r^{-2\alpha}$。若这些增量与旧读数独立，中心性会迫使协方差为零，因此这里不再具有布朗运动的独立增量性质。若 $\alpha$ 达到 $1/2$，甚至固定 $t>0$ 的二阶积分都在 $r=0$ 发散。按均方定义，核在对角上的可积性必须先检查。

<a id="power-kernel-holder-version"></a>

## 1.3 把均方估计变成连续读数

**定理 1.3（连续版本）。** 幂次核卷积有连续版本。对任意固定 $0<\gamma<\beta$，该版本几乎必然在 $[0,T]$ 上满足一个随机常数控制的 $\gamma$-Hölder 估计。

**证明。** 对任意偶整数 $p\ge2$，中心高斯变量的 $p$ 阶绝对矩等于一个只依赖 $p$ 的常数乘其方差的 $p/2$ 次幂。因此定理 1.2 给出 $\mathbb E|Z_{t+h}-Z_t|^p\le C_{\alpha,p}h^{p\beta}$。取 $p$ 足够大使 $p(\beta-\gamma)>1$。

第 $n$ 层时间网格为 $\{jT2^{-n}:0\le j\le2^n\}$。由 Markov 不等式与并集界，该层存在一对相邻网格点的读数差超过 $2^{-n\gamma}$ 的概率至多

$$
C_{\alpha,p}T^{p\beta}2^{-n(p(\beta-\gamma)-1)}.
$$

这组概率可求和，所以几乎必然只在有限层发生上述事件。确实，从第 $N$ 层起任一事件发生的概率由求和尾部控制，尾部趋于零。把有限个例外层的最大差一并计入一个随机常数 $B$，可使每层的相邻差都不超过 $B2^{-n\gamma}$。

现在取两个二进网格点 $s<t$，选 $n\ge0$ 使 $T2^{-(n+1)}<t-s\le T2^{-n}$。把两点分别向下舍入第 $n$ 层，舍入点至多隔一格。从每个舍入点到原时间点可逐层细化，各层至多移过一个相邻格。因此两点间读数差至多 $B2^{-n\gamma}+2B\sum_{j>n}2^{-j\gamma}$，从而至多 $C_{\gamma,T}B|t-s|^\gamma$。所有二进网格点的读数于是唯一延拓为连续函数并保留该界。

对任意固定 $t$，二进网格点 $t_n\to t$ 的原读数由定理 1.2 在 $L^2(\Omega)$ 中趋于 $Z_t$。连续延拓下，同一序列几乎必然趋于延拓在 $t$ 的值，因此两值几乎必然相等。于是所得过程是原过程的连续版本。对两个连续版本，在可数稠密网格上同时相等再用路径连续性，便知二者几乎必然处处相等。$\square$

## 习题

<div data-mb-exercise="sv-01-window">

**1.1　只保留最近一段噪声。** 固定 $0<a\le T$，令 $k(r)=\mathbf1_{(0,a]}(r)$。用 $W$ 写出 $Z_t$。对 $a\le t\le t+h\le T$，计算 $\mathbb E[Z_t Z_{t+h}]$。

</div>

<div data-mb-exercise="sv-01-nonintegrable">

**1.2　截断能否消去对角奇性。** 取 $\alpha\ge1/2$，固定 $t>0$ 并令 $Z_t^{(\varepsilon)}=\int_0^{t-\varepsilon}(t-s)^{-\alpha}\,dW_s$。计算它的方差，证明随 $\varepsilon\downarrow0$ 它没有 $L^2(\Omega)$ 极限。

</div>

<div data-mb-exercise="sv-01-scaling">

**1.3　换时间单位。** 设 $0<\alpha<1/2$ 和 $c>0$。证明在 $t$ 与 $ct$ 均落在给定时间带的范围内，过程 $(Z_{ct})$ 和 $(c^{1/2-\alpha}Z_t)$ 有相同的有限维分布。

</div>

<div data-mb-exercise="sv-01-brownian-correlation">

**1.4　与未加权的噪声读数比较。** 对幂次核，求 $\mathbb E[Z_t W_u]$。当 $u=t>0$ 时，计算 $Z_t$ 与 $W_t$ 的相关系数，说明它随 $\alpha$ 趋于 $0$ 和趋于 $1/2$ 时的极限。

</div>

<div data-mb-exercise="sv-01-regularized-kernel">

**1.5　把核的尖点抬高一点。** 对 $0<\alpha<1/2$，令 $k_\varepsilon(r)=(r+\varepsilon)^{-\alpha}$，把其卷积记为 $Z^{(\varepsilon)}$。证明 $\sup_{0\le t\le T}\mathbb E|Z_t^{(\varepsilon)}-Z_t|^2\le C\varepsilon^{1-2\alpha}$，其中 $C$ 与 $\varepsilon>0$ 无关。

</div>

# 第四十章　相对熵为何能控制到 Gaussian 的二阶距离：一维单调运输的精确余项

第三十八、三十九章研究 Gaussian 概率律之间的二阶 Wasserstein 距离、共同噪声耦合以及 Gaussian 初态的熵—运输比较。此前基于均值和协方差公式的比较只适用于 Gaussian 初态，不能直接用于一般概率密度。本章在一维标准 Gaussian 参考测度下给出一个独立而基本的证明：使用分位数单调耦合，将相对熵改写为运输代价与一个非负导数余项的和，从而得到一般概率律的锐运输—熵不等式。最后明确如何通过近似处理不光滑和不全支撑的目标密度。

## 40.1　标准 Gaussian 参考律与目标

记 $\gamma$ 为实线标准 Gaussian 概率，密度 $\varphi(x)=(2\pi)^{-1/2}e^{-x^2/2}$，分布函数为 $\Phi$。若概率 $\mu\ll\gamma$ 有密度比 $f=d\mu/d\gamma$，定义相对熵

$$
 D(\mu\Vert\gamma)=\int_\mathbb R f\log f\,d\gamma
                 =\int_\mathbb R\log f\,d\mu .
 \tag{40.1}
$$

约定 $0\log0=0$。若 $\mu$ 不绝对连续，则记相对熵为 $+\infty$。相对熵非负，可由 $x\log x-x+1\ge0$ 及 $\int f\,d\gamma=1$ 得出。

对具有有限二阶矩的两个实线概率律，定义 $W_2$ 为所有耦合中二次距离期望最小值的平方根。我们将证明，对一般有限相对熵目标，

$$
 W_2(\mu,\gamma)^2\le 2D(\mu\Vert\gamma).
 \tag{40.2}
$$

这称为标准 Gaussian 的二阶运输—熵不等式（Talagrand 型不等式）。常数二是统一的锐常数，首先从有充分正则性的概率证明，然后扩张到任意有限相对熵的 $\mu$。

## 40.2　正光滑密度的单调分位数映射

先设 $\mu=f\gamma$，其中 $f$ 光滑且存在常数 $0<a\le b<\infty$ 使 $a\le f\le b$。目标的 Lebesgue 密度 $p(y)=f(y)\varphi(y)$ 严格正光滑，其分布函数 $F_\mu$ 为严格递增的从 $\mathbb R$ 到 $(0,1)$ 的映射。定义分位数运输

$$
 T(x)=F_\mu^{-1}(\Phi(x)).
 \tag{40.3}
$$

若 $X\sim\gamma$，则 $\Phi(X)$ 均匀于 $(0,1)$，故 $T(X)\sim\mu$。它是一个合法单调耦合，所以

$$
 W_2(\mu,\gamma)^2\le\int (T(x)-x)^2\,d\gamma(x).
 \tag{40.4}
$$

本章证明上界只需要这个合法耦合性质，并不必须引用一维分位数耦合的二次代价最优性。

由 $F_\mu(T(x))=\Phi(x)$ 求导，$T'(x)=\varphi(x)/p(T(x))>0$。因此

$$
 \log f(T(x))
   =\frac{T(x)^2-x^2}{2}-\log T'(x).
 \tag{40.5}
$$

采用均匀密度比上下界假设，$T$ 光滑、严格增加并且 $T(x)\to\pm\infty$ 当 $x\to\pm\infty$。又 $\int T(x)^2d\gamma(x)=\int y^2\,d\mu(y)\le b$（因 $\int y^2d\gamma=1$），而 $\log f(T)$ 有界，所以式 (40.5) 中 $\log T'$ 绝对可积。

## 40.3　Gaussian 分部积分与非负余项

为了处理单调函数 $T$ 的导数积分，先证明所需边界项消失。由于 $T$ 单调且 $T^2$ 可积，若 $x>0$ 足够大使 $T(x)\ge0$，则

$$
 T(x)^2\gamma([x,\infty))\le
                         \int_{[x,\infty)}T(z)^2\,d\gamma(z).
$$

对 $x\ge1$，高斯尾有下界 $\gamma([x,\infty))\ge c\varphi(x)/x$，其中可取固定正数 $c$：只需对 $z\in[x,x+1/x]$ 积分，并用
$\varphi(z)/\varphi(x)=\exp[-(z^2-x^2)/2]\ge e^{-3/2}$。因此

$$
 |T(x)\varphi(x)|
 \le\left(\int T^2d\gamma\right)^{1/2}
              \frac{\varphi(x)}{\sqrt{\gamma([x,\infty))}}
 \le C\sqrt{x\varphi(x)}\longrightarrow0.
$$

负端同理，使用 $T$ 单调、充分负时 $T(x)\le0$，并在 $(-\infty,x]$ 上比较平方值。故在有限区间上分部积分再令端点趋无穷，由 $\varphi'(x)=-x\varphi(x)$ 得

$$
 \int T'(x)\,d\gamma(x)=\int xT(x)\,d\gamma(x).
 \tag{40.6}
$$

左边因 $T'\ge0$ 可用单调收敛获得，右边因 $x,T(x)\in L^2(\gamma)$ 绝对可积，边界项刚证消失。尤其 $\int T'd\gamma$ 有限。

**定理 40.1（平滑正密度比的精确熵分解）。** 在第40.2节的假设下，有

$$
 D(\mu\Vert\gamma)=
    \frac12\int (T-x)^2\,d\gamma
          +\int[T'-1-\log T']\,d\gamma .
 \tag{40.7}
$$

**证明。** 对 (40.5) 积分，因为 $T$ 将 $\gamma$ 推为 $\mu$，得到

$$
 D(\mu\Vert\gamma)
    =\frac12\int(T^2-x^2)\,d\gamma-\int\log T'\,d\gamma.
$$

将平方差写为 $T^2-x^2=(T-x)^2+2x(T-x)$，再由 (40.6) 和 $\int x^2d\gamma=1$，得 $\int x(T-x)d\gamma=\int(T'-1)d\gamma$，于是得到 (40.7)。证毕。

对正数 $z$，$z-1-\log z\ge0$，且等号恰为一。因此由 (40.4) 立即得到 (40.2)。这里余项的非负性只用标量对数不等式；Gaussian 参考律的作用通过二次势差和分部积分体现。若在此正则类中 (40.7) 的余项为零，则 $T'=1$ 几乎处处；连续性使其处处为一，故 $T(x)=x+c$ 为平移。这与最坏常数由 Gaussian 平移达到的现象一致（一般有限熵的完整等号刻画则尚未由本段证明）。

## 40.4　从正光滑密度比扩张到任意有限熵

若 $D(\mu\Vert\gamma)<\infty$，则 $\mu=f\gamma$ 且 $f\log f$ 可积（负部总有界于 $1/e$）。先证明 $\mu$ 的二阶矩有限。对任意有界实函数 $g$，将参考律倾斜成密度 $e^g/\int e^g d\gamma$ 的概率，应用相对熵非负性，得到

$$
 \int g\,d\mu\le D(\mu\Vert\gamma)+\log\int e^g\,d\gamma .
 \tag{40.8}
$$

取 $g(x)=\min(\lambda x^2,N)$，其中 $0<\lambda<1/2$。右边由有限的 $\log\int e^{\lambda x^2}d\gamma$ 一致控制，令 $N\to\infty$ 用单调收敛，得 $\int x^2d\mu<\infty$。

现在构造恰当的近似。令 $f_N=\min(f,N)/c_N$，$c_N=\int\min(f,N)d\gamma\to1$。因为 $f_N$ 是归一化概率密度且逐点趋 $f$，同时

$$
 \int (1+x^2)|f_N-f|\,d\gamma\longrightarrow0 ,
 \tag{40.9}
$$

这是由 $f$ 与 $x^2f$ 可积及截断、归一化因子趋一得到。此外
$D(f_N\gamma\Vert\gamma)\to D(\mu\Vert\gamma)$：对 $N\ge1$，截断前的 $x\log x$ 负部保持不变、正部由 $f\log f$ 正部控制并逐点趋真值；再利用归一化
$\int f_N\log f_N=c_N^{-1}\int\min(f,N)\log\min(f,N)-\log c_N$
即得。

为使密度比严格正，选 $\varepsilon_N\downarrow0$，令 $g_N=(1-\varepsilon_N)f_N+\varepsilon_N$。由相对熵凸性，

$$
 D(g_N\gamma\Vert\gamma)\le(1-\varepsilon_N)D(f_N\gamma\Vert\gamma).
$$

它有正下界及有限上界，并仍满足 (40.9) 的加权收敛。若两个概率密度相对于同一测度的加权 $L^1$ 差异趋于零，则相应 $W_2$ 距离趋零：将密度的逐点较小者作为共同部分，耦合时令共同部分两变量相同；其余等量剩余质量任意独立归一化后耦合，二次代价由 $2|x|^2+2|y|^2$ 控制，所以总成本至多 $2\int x^2|g_N-f|d\gamma$。这给 $g_N\gamma\to\mu$ 在 $W_2$ 中收敛。

最后用第三十四章的 Gaussian Mehler 算子作正时间平滑：$f_{N,t}=P_tg_N$，其中 $P_tg(x)=\mathbb E g(e^{-t}x+\sqrt{1-e^{-2t}}Z)$、$Z\sim\gamma$。Mehler 核不变性与自伴性使 $f_{N,t}\gamma$ 是 $g_N\gamma$ 经相同 OU 随机通道的输出。正时间时有界输入被 Gaussian 平滑为光滑函数（对其 Lebesgue 积分核逐项微分即可），且上下界保持。由 Jensen 和 Gaussian 不变性，$D(f_{N,t}\gamma\Vert\gamma)\le D(g_N\gamma\Vert\gamma)$。取 $t_N\downarrow0$，共同样本耦合 $X\sim g_N\gamma$ 与 $e^{-t_N}X+\sqrt{1-e^{-2t_N}}Z$ 给距离平方上界

$$
 (1-e^{-t_N})^2\mathbb E X^2+(1-e^{-2t_N}),
$$

因为这些初始二阶矩由 (40.9) 一致有界，所以该界趋零。故光滑正密度比近似 $\mu_N=f_{N,t_N}\gamma$ 在 $W_2$ 中趋于 $\mu$，且

$$
 \limsup_{N\to\infty}D(\mu_N\Vert\gamma)\le D(\mu\Vert\gamma).
$$

对每个 $\mu_N$ 已有 (40.2)，由 $W_2$ 三角不等式令 $N\to\infty$，就得到一般有限熵情形的 (40.2)。还可以保留对分位数耦合本身的代价上界，供下一章使用。记 $Q_N,Q$ 为 $\mu_N,\mu$ 的广义分位数。上述 $W_2$ 收敛蕴含弱收敛，因此分布函数在目标分布函数 $F$ 的连续点收敛。对任意 $Q$ 在 $u\in(0,1)$ 处连续的点，给定 $\eta>0$，选充分小的 $\delta>0$ 使 $Q(u-\delta),Q(u+\delta)$ 都落在 $Q(u)$ 的 $\eta/2$ 邻域内；再取 $F$ 的连续点 $x_-,x_+$ 在 $Q(u)$ 的 $\eta$ 邻域内，分别略小于 $Q(u-\delta)$、略大于 $Q(u+\delta)$。于是 $F(x_-)<u<F(x_+)$，充分大的 $N$ 有 $F_N(x_-)<u<F_N(x_+)$，从而 $x_-\le Q_N(u)\le x_+$。这证明 $Q_N(u)\to Q(u)$，因单调 $Q$ 只有至多可数个不连续点，故几乎处处收敛。每个 $\mu_N$ 的分位数耦合由式 (40.7) 本身给代价至多 $2D(\mu_N\Vert\gamma)$。以同一均匀变量 $u$ 取分位数，用 Fatou 引理得到

$$
 \int_0^1 |Q(u)-\Phi^{-1}(u)|^2\,du
  \le\liminf_N\int_0^1 |Q_N(u)-\Phi^{-1}(u)|^2\,du
  \le2D(\mu\Vert\gamma).
 \tag{40.10}
$$

故一般目标的单调分位数耦合本身也满足该界，无须另外假定其最优性。若熵为无穷且两测度具有有限二阶矩，则运输—熵不等式本来就平凡成立。

## 40.5　常数的锐性

取 $\mu$ 为 $N(c,1)$，即标准 Gaussian 的任意非零平移。密度比为 $f(y)=e^{cy-c^2/2}$，所以

$$
 D(\mu\Vert\gamma)=\int(cy-c^2/2)d\mu(y)=c^2/2 .
$$

平移耦合 $T(x)=x+c$ 给 $W_2^2\le c^2$。反之任意耦合差的期望为 $c$，由 Jensen 不等式二次成本不小于 $c^2$，故 $W_2^2=c^2=2D$。这证明常数二不能统一缩小。虽然该平移的密度比通常并非有界，本章已完成向一般有限熵的扩展，所以此锐例完全在定理的适用范围内。

**小结。** 一维 Gaussian 运输—熵不等式可以从分位数映射的密度变换直接获得。对平滑正目标，熵等于二次运输代价的一半加 $T'-1-\log T'$ 的非负余项；用截断、混合、Mehler 平滑及二阶矩控制，可安全扩张到所有有限相对熵目标。平移证明了统一常数锐性。

## 习题

<div data-mb-exercise="ch40-ex01">

取 $\mu=N(2,1)$，计算 $D(\mu\Vert\gamma)$ 及二阶运输距离平方，并核查常数二的锐性。

</div>

<div data-mb-exercise="ch40-ex02">

取非标准方差的 $\mu=N(0,\lambda)$，$\lambda>0$。使用分位数映射 $T(x)=\sqrt\lambda x$ 及式 (40.5) 直接计算相对熵，再核查 (40.7) 的代数关系。

</div>

<div data-mb-exercise="ch40-ex03">

证明 $z-1-\log z\ge0$ 对全部 $z>0$ 成立，并指出等号条件。说明在第40.3节的正则类中若积分余项为零，为什么 $T$ 必为平移。

</div>

<div data-mb-exercise="ch40-ex04">

由 (40.8) 取 $\lambda=1/4$，给有限相对熵目标的二阶矩一个显式界。提示：$\int e^{x^2/4}d\gamma=\sqrt2$。

</div>

<div data-mb-exercise="ch40-ex05">

若 $\mu=f\gamma,\nu=g\gamma$ 都具有有限二阶矩，证明

$$
 W_2(\mu,\nu)^2\le 2\int x^2|f-g|d\gamma .
$$

明确构造所需耦合（可以使用共同密度部分与归一化剩余质量）。

</div>

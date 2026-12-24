# 第二十八章　大幂次系数的均匀局部极限：高斯因子与格距修正

前一章已经将非负多项式的高次幂系数表示为正实鞍点的指数权重乘一项概率。在最优倾斜下，该概率的目标恰为随机和的均值。普通中心极限定理告诉我们，均值附近宽度为平方根量级的一段区间有非平凡概率，却不能直接算区间中的某一个整数点。要得到精确的系数渐近，必须从 Fourier 反演式证明一个局部极限定理，并同时照顾系数支撑的算术周期。本章在固定的有限多项式下完成整个估计和均匀性证明。

## 28.1　先把所有大小放到没有公因子残留的整数格

沿用上一章的多项式 $A(z)=\sum_{j\in S}a_j z^j$（$|S|\ge2$、$a_j>0$），最小指数 $b$、最大指数 $c$、格距 $h=\gcd\{j-b:j\in S\}$。令 $Y_R=(X_R-b)/h$，其中 $X_R$ 按 (27.1) 分布。则 $Y_R$ 的固定有限整数支撑包含零，并且其中所有整数的最大公因数为一。其均值、方差分别为
$$
 \nu(R)=\frac{\mu(R)-b}{h},\qquad
 v(R)=\frac{\sigma^2(R)}{h^2}>0 .
 \tag{28.1}
$$
若 $k\equiv nb\pmod h$，则
$$
 \Pr\left(\sum_{\ell=1}^n X_{R,\ell}=k\right)
 =\Pr\left(\sum_{\ell=1}^n Y_{R,\ell}=\frac{k-nb}{h}\right).
$$
若该整除条件不成立，概率为零。在倾斜参数选成 $R=R(k/n)$ 时，右边的目标整数恰是 $n\nu(R)$。

对 $Y_R$ 的特征函数记
$$
 \varphi_R(t)=\mathbb E(e^{itY_R}),\qquad
 \psi_R(t)=e^{-it\nu(R)}\varphi_R(t)
          =\mathbb E(e^{it(Y_R-\nu(R))}).
$$
后者是中心化特征函数。由于支撑含零且公因数一，若 $t\in[-\pi,\pi]$ 且 $t\ne0$，就有 $|\varphi_R(t)|<1$。事实上等号意味着单位圆上的有限凸组合仍有模一，因此所有支撑点对应的相位均相同；零为支撑点，所以这共同相位必须为一。各大小整数的公因数一，再由 Bézout 恒等式得 $e^{it}=1$，在该区间只可能 $t=0$，矛盾。所有支撑点的概率对 $R>0$ 均严格正，故等号分析无漏项。这一步正是格距归一化的作用；若在原始大小空间存在多个相位峰，直接只取零角附近的积分会少一个格距倍数。

## 28.2　均值点的 Fourier 积分给一个局部定理

设 $I$ 是 $(0,\infty)$ 中的紧区间。由于有限支撑和 (28.1)，$v(R)$ 在 $I$ 上连续且有严格正的下界 $v_{\min}$，并有有限上界。

**引理 28.1（均匀的中心局部概率）。** 只取 $R\in I$ 且 $n\nu(R)$ 为整数的情形，有
$$
 \Pr\left(\sum_{\ell=1}^nY_{R,\ell}=n\nu(R)\right)
       =\frac{1+o(1)}{\sqrt{2\pi n v(R)}} ,
 \tag{28.2}
$$
其中 $o(1)$ 随 $n\to\infty$ 一致于上述所有 $R$。

**证明。** 对任意整数目标 $\ell$，由于整数 Fourier 正交关系 $\frac1{2\pi}\int_{-\pi}^{\pi}e^{it(j-\ell)}dt$ 在 $j=\ell$ 时为一、否则为零，得精确反演公式
$$
 \Pr\left(\sum_{\ell'=1}^nY_{R,\ell'}=\ell\right)
       =\frac1{2\pi}\int_{-\pi}^{\pi}
             \varphi_R(t)^n e^{-it\ell}\,dt.
$$
选择 $\ell=n\nu(R)$ 后，指数因子恰中心化，积分变成 $\psi_R(t)^n$。

接下来需要两个一致控制。从有限支撑及 $\nu$ 的有界性出发，Taylor 展开在 $R\in I$ 上一致给
$$
 \psi_R(t)=1-\tfrac12v(R)t^2+O(|t|^3)\quad(t\to0);
$$
一次项由中心化均值零消去，三阶余项可用 $|Y_R-\nu(R)|$ 的统一有界性控制。在充分小的 $|t|\le\delta$ 上，所有 $\psi_R(t)$ 都落在以一为中心的小复圆盘内，选取在一处为零的对数分支，利用 $\log(1+w)=w+O(|w|^2)$ 得一致展开
$$
 \log\psi_R(t)=-\tfrac12 v(R)t^2+O(|t|^3).
 \tag{28.3}
$$
缩小共同的 $\delta>0$，可使误差实部至多 $v_{\min}t^2/4$，故
$$
 |\psi_R(t)|\le e^{-v_{\min}t^2/4}\qquad(|t|\le\delta,\ R\in I).
 \tag{28.4}
$$
对于 $\delta\le|t|\le\pi$，上节已证明对所有 $R>0$ 模严格小于一。由于 $(R,t)$ 在紧集上变化且函数连续，存在与 $R$ 无关的 $\kappa<1$ 使此范围 $|\psi_R(t)|\le\kappa$。

将积分分成近零与远离零两部分。远部分乘以 $\sqrt n$ 后至多为 $2\pi\sqrt n\,\kappa^n\to0$，一致于 $R$。近部分换元 $t=x/\sqrt n$，得到
$$
 \sqrt n\int_{-\delta}^{\delta}\psi_R(t)^n\,dt
    =\int_{-\delta\sqrt n}^{\delta\sqrt n}
                    \psi_R(x/\sqrt n)^n\,dx .
$$
在任意固定的 $|x|\le M$ 范围，式 (28.3) 表明
$$
 \psi_R(x/\sqrt n)^n
       =\exp\!\left(-\tfrac12v(R)x^2+O(M^3/\sqrt n)\right);
$$
因此它一致于 $R$ 和 $x$ 趋于对应的 Gaussian 函数 $e^{-v(R)x^2/2}$（这里的目标函数也随 $R$ 变化，所说是一致的函数差趋零）。在 $M<|x|\le\delta\sqrt n$ 范围，由 (28.4) 其模不超过 $e^{-v_{\min}x^2/4}$，这个可积函数的尾积分可随 $M\to\infty$ 一致任意小；Gaussian 目标在 $|x|>M$ 的尾也有同样控制。先取 $M$ 足够大，再令 $n$ 大，严格得到
$$
 \sqrt n\int_{-\pi}^{\pi}\psi_R(t)^n\,dt
       =\int_{\mathbb R} e^{-v(R)x^2/2}dx+o(1)
       =\sqrt{\frac{2\pi}{v(R)}}+o(1)
$$
一致成立。Gaussian 积分最后一式由标准平方积分的极坐标变换得到。乘回 $1/(2\pi\sqrt n)$，得到 (28.2)。因为 $v(R)$ 在 $I$ 上有正下界和有限上界，绝对 $o(1)$ 可换成所示相对 $o(1)$。证明未把非均匀的单点中心极限定理粗略应用到随 $n$ 改变的倾斜参数上。

## 28.3　大幂次系数的主渐近式

**定理 28.2（内部格距的统一鞍点渐近）。** 固定紧区间 $J\subset(b,c)$。对所有满足 $m=k/n\in J$ 的正整数 $n$ 与整数 $k$：
- 若 $k\not\equiv nb\pmod h$，则 $[z^k]A(z)^n=0$。
- 若 $k\equiv nb\pmod h$，令 $R=R(m)$ 为唯一鞍点，则当 $n\to\infty$，
$$
 [z^k]A(z)^n
 =\frac{h\, A(R)^n R^{-k}}
         {\sqrt{2\pi n\,\sigma^2(R)}}(1+o(1))
 =\frac{h\,e^{n\mathcal E(m)}}{\sqrt{2\pi n\,\sigma^2(R)}}(1+o(1)),
 \tag{28.5}
$$
其中误差一致于所有这样满足条件的 $k$。

**证明。** 无效同余条件已在上一章证明。对有效同余，$\mu(R)=k/n$，转为 $Y_R$ 后目标为整数 $n\nu(R)=(k-nb)/h$。$R(m)$ 连续且正，$m$ 限于内部紧区间 $J$，所以其全部取值落在正实数的某个紧区间 $I$。应用引理 28.1，再用 $v(R)=\sigma^2(R)/h^2$，得
$$
 \Pr\left(\sum X_{R,\ell}=k\right)
 =\frac{h}{\sqrt{2\pi n\,\sigma^2(R)}}(1+o(1)).
$$
将它和式 (27.2) 相乘即得前一表达式，再使用 (27.5) 即得后一式。引理的误差对 $R$ 一致，因而也对所有上述 $k$ 一致。

这意味着在有效格距且斜率位于紧内部范围时，系数从充分大的 $n$ 起必为正，因为渐近式右侧主项为严格正且相对误差趋零。所以先前 “同余只是必要条件” 的有限 $n$ 问题不会永远在这一固定内部范围内造成缺失。还说明对任一这样的序列，$\frac1n\log[z^k]A(z)^n-\mathcal E(k/n)\to0$；局部概率因子只影响次指数尺度。若 $k/n$ 逼近最小或最大大小，相应方差可能趋零，定理的统一论证就不再适用，不能直接将 (28.5) 延伸至边界。

这是有限非负多项式版本的“大幂次”鞍点方法；更一般的解析生成函数情形需要检查额外的解析性、半径和周期条件，可参看 Flajolet 与 Sedgewick 的 [Analytic Combinatorics](https://algo.inria.fr/flajolet/Publications/book.pdf) 中大幂次分析。本章已从有限随机变量的反演式独立证明了所用版本。

## 28.4　固定倾斜时，均值附近的系数给高斯形状

取固定 $R_0>0$，记 $m_0=\mu(R_0)$、$\sigma_0^2=\sigma^2(R_0)>0$，以及 $p_{R_0}$ 的独立样本和 $S_n$。若 $k\equiv nb\pmod h$ 且 $k=nm_0+O(\sqrt n)$，则也可由定理 28.2 推出通常的局部高斯形式。

**推论 28.3（中央窗口中的局部近似）。** 固定常数 $C_0>0$，对所有满足 $|k-nm_0|\le C_0\sqrt n$ 的有效整数格点，
$$
 \Pr(S_n=k)
   =\frac{h}{\sqrt{2\pi n\sigma_0^2}}\,
        \exp\!\left(-\frac{(k-nm_0)^2}{2n\sigma_0^2}\right)(1+o(1))
 \tag{28.6}
$$
一致成立，非格点概率仍为零。

**证明。** 写 $\delta=k/n-m_0$。固定 $m_0$ 在严格内部，$|\delta|\le C_0/\sqrt n$ 时最终全落在一点附近的内部紧区间。由 (27.6) Taylor 展开，
$$
 \mathcal E(m_0+\delta)
 =\mathcal E(m_0)-\delta\log R_0
         -\frac{\delta^2}{2\sigma_0^2}+O(|\delta|^3).
$$
将定理 28.2 的系数渐近除以 $A(R_0)^nR_0^{-k}$，按 (27.2) 即为固定倾斜分布的概率。其指数为
$$
 n\mathcal E(k/n)-n\log A(R_0)+k\log R_0
   =-\frac{n\delta^2}{2\sigma_0^2}+O(n|\delta|^3),
$$
因为 $\mathcal E(m_0)=\log A(R_0)-m_0\log R_0$，常数项和一次项同时抵消。剩余 $O(n|\delta|^3)=O(n^{-1/2})$ 一致趋零。又 $R(k/n)\to R_0$、相应方差一致趋于 $\sigma_0^2$，故 (28.5) 的前因子趋成所示前因子。整理得到 (28.6)。

例如 $A(z)=1+z+z^2$ 时 $m_0=1$ 对应 $R_0=1$、$\sigma_0^2=2/3$，所以中心系数
$$
 [z^n](1+z+z^2)^n
     \sim \frac{\sqrt3}{2\sqrt{\pi n}}3^n.
$$
若 $A(z)=1+z^2$，中心附近的合法格点只能为偶数，格距为二；其单点概率主项多出因子二，而不是通过普通高斯密度就能自动得出。

## 习题

<div data-mb-exercise="ch28-ex01">

对 $A(z)=1+z$，固定内部斜率范围 $m=k/n\in[\epsilon,1-\epsilon]$（$0<\epsilon<1/2$），用定理 28.2 推导二项系数的均匀主渐近式。注明指数中的二元熵。

</div>

<div data-mb-exercise="ch28-ex02">

取 $A(z)=z^2+2z^5+z^8$。计算目标 $k=5n$ 的格距、鞍点、方差及系数主渐近。利用 $A(z)=z^2(1+z^3)^2$ 将该系数写成一个准确的二项系数核对。

</div>

<div data-mb-exercise="ch28-ex03">

对 $A(z)=1+z+z^2$，求 $k=n+\lfloor c_0\sqrt n\rfloor$ 的系数与中心系数的比的极限，$c_0$ 为固定实数。

</div>

<div data-mb-exercise="ch28-ex04">

设 $A(z)=1+3z+2z^2=(1+z)(1+2z)$，$n$ 是六的倍数且 $k=7n/6$。计算鞍点、方差及主渐近式。可将 $R=1$ 的单次大小分解为两个独立 Bernoulli 变量。

</div>

<div data-mb-exercise="ch28-ex05">

考虑 $A(z)=1+z^4$，取总大小 $k$ 在 $2n$ 附近的 $O(\sqrt n)$ 窗口中。写出符合条件的系数的局部高斯主项，以及不符合条件者的精确值。解释为什么不能忘去格距因子。

</div>

[查看习题解答](SOLUTIONS.md#第二十八章)

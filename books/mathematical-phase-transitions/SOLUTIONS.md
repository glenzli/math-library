# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 按定义 1.1，一格环的自键乘积为 $\sigma_1^2=1$。两种构型的能量为 $-J-h$ 与 $-J+h$，所以
$$
Z_1=e^{\beta(J+h)}+e^{\beta(J-h)}
=2e^{\beta J}\cosh(\beta h).
$$
这也等于 $\operatorname{tr}(M)=a+d$。

两格环中，键的乘积和是 $\sigma_1\sigma_2+\sigma_2\sigma_1=2\sigma_1\sigma_2$。这是两个按下标计数的键，不是一条无序的边。两个同向构型的能量分别为 $-2J-2h$ 和 $-2J+2h$；两个反向构型的能量均为 $2J$。因此
$$
Z_2=2e^{2\beta J}\cosh(2\beta h)+2e^{-2\beta J}.
$$
直接乘矩阵，$M^2$ 的两个对角元为 $a^2+b^2$ 和 $d^2+b^2$，其和 $a^2+d^2+2b^2$ 正是上式，与命题 1.2 相符。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 给定反向键的候选集合，对其中的键取 $\varepsilon_i=-1$，对其余键取 $\varepsilon_i=1$。若构型实现这组选择，便有 $\sigma_{i+1}=\varepsilon_i\sigma_i$。从 $\sigma_1$ 递推一圈得到
$$
\sigma_{N+1}=\left(\prod_{i=1}^N\varepsilon_i\right)\sigma_1.
$$
按定义 1.1，这要等于 $\sigma_1$，所以反向键数必须为偶数。反过来，若它是偶数，任选 $\sigma_1=+1$ 或 $-1$，递推都能闭合，而且给定 $\sigma_1$ 后其余各格没有选择。因此恰有两个构型。

有 $k$ 条反向键时，能量为 $-J(N-k)+Jk=-J(N-2k)$。按集合的大小分组，
$$
Z_N=2\sum_{\substack{0\le k\le N\\ k\text{ 为偶数}}}
\binom Nk e^{\beta J(N-2k)}.
$$
记 $A=e^{\beta J}$、$B=e^{-\beta J}$。在 $(A+B)^N+(A-B)^N$ 的展开中，$B$ 的奇次项相消，偶次项各出现两次，所以
$$
Z_N=(A+B)^N+(A-B)^N.
$$
由命题 1.3，在 $h=0$ 时 $A+B=\lambda_+$、$A-B=\lambda_-$，与迹公式的对角化结果一致。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 由命题 1.6，
$$
f_N-f=-\frac{1}{\beta N}\log(1+r^N).
$$
由于 $|r|<1$，$\log(1+r^N)$ 与 $r^N$ 同号，两者也同时为零。再由命题 1.3，$r$ 与 $J$ 同号。因此 $J>0$ 时恒有 $f_N<f$；$J=0$ 时恒有 $f_N=f$；$J<0$ 时，偶数 $N$ 给出 $f_N<f$，奇数 $N$ 给出 $f_N>f$。

命题 1.3 的表达式表明，$|r|$ 在正温参数域内连续：两根连续，且分母 $\lambda_+$ 从不为零。连续函数在非空紧集 $K$ 上取得最大值，而每点的 $|r|<1$，故 $\max_K|r|<1$。取 $\max_K|r|<q<1$，并令 $\beta_*=\min_K\beta$。这个最小值也能取到，因此 $\beta_*>0$。对 $K$ 上的任一点和任意 $N\ge 1$，命题 1.6 的误差界给出
$$
|f_N-f|
\le \frac{q^N}{\beta_* N(1-q^N)}
\le \frac{1}{\beta_*(1-q)}\,\frac{q^N}{N}.
$$
取 $C=1/(\beta_*(1-q))$ 即可。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 在按 $+1,-1$ 排列的自旋基底下，$D_{s,s}=s$。展开迹可得
$$
\operatorname{tr}(D M^k D M^{N-k})
=\sum_{s,t\in\{+1,-1\}} st\,(M^k)_{s,t}(M^{N-k})_{t,s}.
$$
固定 $\sigma_1=s$ 和 $\sigma_{k+1}=t$。第一段矩阵幂对从第 $1$ 格到第 $k+1$ 格的中间自旋求和，第二段则对从第 $k+1$ 格回到第 $1$ 格的中间自旋求和。两段合起来恰好覆盖全部 $N$ 条键。按命题 1.2 证明中的乘积公式，展开后的每个构型贡献 $\sigma_1\sigma_{k+1}e^{-\beta H_N(\sigma)}$。除以 $Z_N$，便得到所求期望。

由命题 1.3 在零场下的对角化，$u_\pm=(1,\pm1)^{\mathsf T}/\sqrt{2}$ 分别是 $\lambda_\pm$ 的特征向量，而且 $Du_+=u_-$、$Du_-=u_+$。于是 $D M^k D M^{N-k}$ 在 $u_+$ 方向上的倍数为 $\lambda_-^k\lambda_+^{N-k}$，在 $u_-$ 方向上的倍数为 $\lambda_+^k\lambda_-^{N-k}$。把这两个倍数相加得到迹，再用命题 1.3 的 $Z_N$ 公式，分子分母同除以 $\lambda_+^N$，得到
$$
\langle\sigma_1\sigma_{k+1}\rangle_N
=\frac{r^k+r^{N-k}}{1+r^N}.
$$
固定 $\beta,J,k$，当 $N\to\infty$ 时，因 $|r|<1$，$r^{N-k}$ 和 $r^N$ 都趋于零。极限为 $r^k$，其中 $r=\tanh(\beta J)$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 由定义 1.1，在零场下两个全同向构型各有权重 $e^{N\beta J}$。由命题 1.3 的零场公式，令 $x=e^{-2\beta J}\in(0,1)$，有
$$
Z_N=e^{N\beta J}\big((1+x)^N+(1-x)^N\big),
\qquad
p_N(\beta)=\frac{2}{(1+x)^N+(1-x)^N}.
$$
固定 $\beta$ 时，$(1+x)^N$ 随 $N$ 趋于无穷，所以 $p_N(\beta)\to 0$。固定 $N$ 时，$\beta\to\infty$ 使 $x\to 0$，两个幂都趋于 $1$，因而 $p_N(\beta)\to 1$。两个迭代极限按题中次序分别为 $0$ 和 $1$。

令 $x_N=e^{-2\beta_N J}$。由 $Nx_N\to c<\infty$，有 $x_N\to0$ 且 $Nx_N^2=(Nx_N)x_N\to0$。在 $|y|\le 1/2$ 上，$\log(1+y)$ 的二阶导数绝对值不超过 $4$。在 $y=0$ 处作一阶泰勒展开，得到 $|\log(1+y)-y|\le 2y^2$。分别代入 $y=x_N$ 和 $y=-x_N$，可得
$$
N\log(1+x_N)\to c,\qquad N\log(1-x_N)\to -c.
$$
因此两个幂分别趋于 $e^c$ 和 $e^{-c}$，所求极限为
$$
\lim_{N\to\infty}p_N(\beta_N)=\frac{2}{e^c+e^{-c}}=\frac{1}{\cosh c}.
$$

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 构型 $(+,+)$ 和 $(-,-)$ 分别有 $M_2=1,-1$，权重为 $e^{a+2b},e^{a-2b}$。其余两个构型的 $M_2=0$，权重都为 $1$。因此
$$
Z_2(a,b)=2+2e^a\cosh(2b),\qquad
\mathbb E M_2=\frac{e^a\sinh(2b)}{1+e^a\cosh(2b)},\qquad
\mathbb E M_2^2=\frac{e^a\cosh(2b)}{1+e^a\cosh(2b)} .
$$
取 $b=0$，均值为零，平方均值是 $e^a/(1+e^a)$，其关于 $a$ 的导数为 $e^a/(1+e^a)^2>0$。这分别反映了正负对称以及大磁化构型变多。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 记 $\Phi=\Phi_{a,b}$。由于 $\Phi'=am+b-\operatorname{arctanh}m$ 在左端附近为正、右端附近为负，每个全局极大点都在 $(-1,1)$ 中。取一个极大点 $m_0$，则 $\Phi'(m_0)=0$。令 $m_N$ 为最近格点，$|m_N-m_0|\le1/N$；对充分大 $N$，两点落在一个包含 $m_0$ 的固定紧子区间内。若在该区间上 $|\Phi''|\le K$，则 Taylor 公式给出
$$
0\le P(a,b)-\Phi(m_N)\le \frac{K}{2N^2}.
$$
网格最大值 $G_N$ 不低于 $\Phi(m_N)$，且不高于 $P(a,b)$。最后用定理 2.6 证明中的 $|P_N-G_N|\le\log(N+1)/N$，相加即得所述结论。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** Gibbs 权重只依赖 $S_N$，所以在格点的任意排列下不变，所有不同格点对的 $\mathbb E(\sigma_i\sigma_j)$ 都相同。利用 $\sigma_i^2=1$，得到
$$
N^2\mathbb E M_N^2=\mathbb E S_N^2=N+N(N-1)\mathbb E(\sigma_1\sigma_2).
$$
于是 $\mathbb E(\sigma_1\sigma_2)=(N\mathbb E M_N^2-1)/(N-1)$。由命题 2.7，$a\le1$ 时 $\mathbb E M_N^2\to0$，$a>1$ 时 $\mathbb E M_N^2\to m_*^2$：可直接用在 $[-1,1]$ 上有界连续的平方函数检验。故相关的极限分别为 $0$ 与 $m_*^2>0$。符号相反的两峰给相同的磁化平方，不会像均值那样彼此抵消。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 对 $m>0$，$\Phi_{a,b}(m)-\Phi_{a,b}(-m)=2bm>0$；在 $0$ 处导数为 $b>0$。因此全局极大点一定是正的，且在开区间 $(0,1)$ 内。它满足 $m(g(m)-a)=b$，其中 $g$ 如命题 2.7。因为右端为正，必须有 $m>m_*$。在 $(m_*,1)$ 上，$m$ 和 $g(m)-a$ 都严格递增且为正，乘积从零增到无穷大，所以恰有一个解。这就证明极大点唯一。

先固定 $b>0$，由定理 2.6，$M_N$ 向 $m_b$ 集中，且其绝对值至多为 $1$，所以其均值趋于 $m_b$。由定理 2.8 的证明，$b\downarrow0$ 时 $m_b\to m_*$。第一个极限为 $m_*$。反过来，对固定 $N$，均值是有限指数和的比值，关于 $b$ 连续；其零场值由翻转所有自旋的对称性为零。因此先令 $b\downarrow0$ 得零，第二个极限也为零。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 记 $\delta=a-1>0$。因 $g$ 在 $(0,1)$ 上从 $1$ 严格增大，由 $g(m_*)=a\downarrow1$ 得 $m_*\to0$。几何级数或 $\operatorname{arctanh}$ 的 Taylor 展开给出
$$
g(m)=1+\tfrac13m^2+O(m^4).
$$
同时，积分式中 $(1-m^2t^2)^{-1}\ge1+m^2t^2$，故 $\delta\ge m_*^2/3$，且 $m_*^4=O(\delta^2)$。代回上面的展开，得到 $m_*^2=3\delta+O(\delta^2)$。

再由 $s'(m)=-\operatorname{arctanh}m=-m-m^3/3+O(m^5)$、$s(0)=\log2$，
$$
\Phi_{a,0}(m_*)-\log2
=\tfrac{\delta}{2}m_*^2-\tfrac1{12}m_*^4+O(m_*^6)
=\left(\tfrac32-\tfrac{9}{12}\right)\delta^2+O(\delta^3).
$$
用 $P(a,0)=\Phi_{a,0}(m_*)$ 即得到压力的展开。二次非零项只出现在 $a>1$ 一侧。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 由引理 3.1，去掉前两项后剩下 $\sum_{j=3}^\infty m^{2j}/((2j-1)(2j))$。每项非负，且此处每项分母都至少为 $5\cdot6=30$，故余项不超过 $m^6\sum_{j=0}^\infty m^{2j}/30=m^6/(30(1-m^2))$。对 $N>R^4$，代入 $|m|\le RN^{-1/4}$ 得
$$
0\le N\bigl(I(m)-m^2/2\bigr)-y^4/12
\le \frac{R^6}{30\sqrt N\,(1-R^2/\sqrt N)} .
$$
右端随 $N\to\infty$ 为零，并且与该范围内的 $y$ 取值无关。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 总磁化是 $S_N=2k-N$，所以它与 $N$ 同奇偶；即便 $\sqrt N$ 不是整数，长度为 $2\sqrt N$ 的区间 $[-\sqrt N,\sqrt N]$ 也包含 $\sqrt N+O(1)$ 个这样的格点，因为格距是 $2$。对应的 $Y_N$ 值均满足 $|y_k|\le N^{-1/4}$。由推论 3.4 和密度在零处连续，在这些格点上有一致的估计
$$
\mathbb P(Y_N=y_k)=\Delta_N(1/C+o(1)),\qquad
\Delta_N=2N^{-3/4}.
$$
乘以格点数后得到 $\mathbb P(|S_N|\le\sqrt N)\sim (2/C)N^{-1/4}$。若错误地每个整数都算作一个格点，常数会错一倍。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 写 $g(y)=e^{-y^4/12}$。由 $g'(y)=-y^3g(y)/3$，
$$
\frac{d}{dy}(y^{j+1}g(y))=(j+1)y^j g(y)-\tfrac13 y^{j+4}g(y).
$$
从 $-\infty$ 到 $\infty$ 积分，边界项为零，因为四次指数衰减快于任何多项式。两边除以 $C=\int_{\mathbb R}g$，得 $\mathbb E Y^{j+4}=3(j+1)\mathbb E Y^j$。依次取 $j=0$ 与 $j=4$ 得 $\mathbb E Y^4=3$、$\mathbb E Y^8=3\cdot5\cdot3=45$。函数 $y^8$ 连续且至多多项式增长，定理 3.3 即给出 $\mathbb E Y_N^8\to45$；仅有弱收敛本身不足以推出这个矩极限。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 设 $x_k=\sqrt N\,m_{k,N}$，格距 $\Delta=2/\sqrt N$，并仍记 $A_N(x_k)=w_N(k)/(2^N\sqrt{2/(\pi N)})$，此处用固定的参数 $a,b=0$。对 $x$ 的每个固定有界区间，令 $m=x/\sqrt N$。由引理 3.1，
$$
N(\Phi_{a,0}(m)-\log2)=-(1-a)x^2/2+O(x^4/N),
$$
而引理 3.2 的前因子 $(1-m^2)^{-1/2}(1+O(1/N))$ 一致趋于 $1$。所以在该区间内，格点权重一致趋近 $e^{-(1-a)x^2/2}$。

对任意格点，由 $I(m)\ge m^2/2$，上述指数不超过 $-(1-a)x^2/2$。若 $|m|\le1/2$，再用引理 3.2 得 $A_N(x_k)\le C_a e^{-(1-a)x_k^2/2}$。和定理 3.3 的尾和估计一样，乘以格距的两侧尾和可用相应的高斯尾积分控制。若 $|m|>1/2$，则 $x_k^2>N/4$，用引理 2.5 得
$$
A_N(x_k)\le \sqrt{\pi N/2}\exp(-(1-a)N/8).
$$
乘上格距与至多 $N+1$ 个格点后仍趋于零。因而对任意有界连续检验函数，乘以格距后的加权和趋于它对高斯形权重的积分。以常数函数的积分为分母，即得均值 $0$、方差 $(1-a)^{-1}$ 的高斯分布。

最后，
$$
\frac{Z_N(a,0)}{2^N}
=\sqrt{\frac{2}{\pi N}}\sum_k A_N(x_k)
=\frac{1}{\sqrt{2\pi}}\Delta\sum_k A_N(x_k)
\longrightarrow
\frac{1}{\sqrt{2\pi}}\int_{\mathbb R}e^{-(1-a)x^2/2}\,dx
=(1-a)^{-1/2}.
$$

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 每个格点磁化值为 $m$ 时，其权重关于 $b$ 的导数等于 $Nm$ 乘以权重。对均值的分子与分母按商法则求导，得
$$
\partial_b\mathbb E_{N,a,b}M_N
=N\mathbb E_{N,a,b}M_N^2-N(\mathbb E_{N,a,b}M_N)^2.
$$
在 $a=1,b=0$，因 $Y_N=N^{1/4}M_N$，右端除以 $N^{1/2}$ 后正是 $\operatorname{Var}(Y_N)$。由定理 3.3 与例题 3.5，其极限为 $\sqrt{12}\,\Gamma(3/4)/\Gamma(1/4)$。

对极限密度，固定 $\alpha$，写 $C(\gamma)=\int_{\mathbb R}e^{\alpha y^2/2+\gamma y-y^4/12}\,dy$。在任一有界的 $\gamma$ 区间（例如 $|\gamma|\le B$），前两阶导数被
$$
(1+y^2)\exp(|\alpha|y^2/2+B|y|-y^4/12)
$$
控制，后者可积。故可在积分号下求导两次。极限均值为 $C'(\gamma)/C(\gamma)$，其导数是 $C''(\gamma)/C(\gamma)-(C'(\gamma)/C(\gamma))^2$，恰为相应的方差。这同时给出了窗口参数中的响应公式。

</div>


## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 在负矩形内部，两端都翻转的键仍对齐；矩形以外也没有变化。只有穿过矩形周边的键由对齐变为反向。两条长边各切到 $a$ 条键，两条短边各切到 $b$ 条，共 $2(a+b)$ 条。每条在 (4.1) 的指数里从 $+K$ 变为 $-K$，故负矩形配置的权重除以全正配置的权重为
$$
e^{-4K(a+b)}.
$$
在 $a=2,b=3$ 时为 $e^{-20K}$。这个比值也等于两个配置的概率比，因为用的是同一个边界条件与同一个归一化因子。决定代价的是那些变号而不是那些被翻转了端点的键，因此阶数是周长而非面积。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 两个负点斜对角相邻但不是近邻，所以各自的四条入射原格键都反向，并且这八条键互不相同。第一组的对偶边围成以 $(0,0)$ 为中心的单位方形，第二组围成以 $(1,1)$ 为中心的单位方形。它们恰在 $(1/2,1/2)$ 共用一个顶点，那里度为四，但它们没有共用边，所以本身就是一个拆成两条简单圈的分解。原点射线沿 $y=0$ 向右，只在 $(1/2,0)$ 横穿第一方形的右边，不会遇到第二方形（其最低高度为 $1/2$）。共有八条反向键，权重比为 $e^{-16K}$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 把 $\ell$ 写成 $2m$，$m\ge2$，令 $r=q^2<1$。引理 4.4 与命题 4.3 给出
$$
\mu_{\Lambda_N}^+(\sigma_x=-1)\le
\frac13\sum_{m\ge2}m r^m
=\frac{r^2(2-r)}{3(1-r)^2}
=\frac{q^4(2-q^2)}{3(1-q^2)^2}.
$$
中间的和式可由 $\sum_{m\ge2}r^m=r^2/(1-r)$ 微分后乘 $r$ 得到。若 $K\ge\tfrac12\log6$ 则 $q\le1/2$、$r\le1/4$，原和式随 $r$ 不减，故界为 $7/108$。由 $\mathbb E\sigma_x=1-2\mu(\sigma_x=-1)$，磁化至少为 $47/54$。这里只是将不可能出现的奇数圈剔除，没有把原来可能重叠的轮廓事件当成互斥事件。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 令 $I_\gamma$ 为圈内格点集，$\ell$ 为圈长。翻转后减翻转前的交互能为 $-2J\ell$，但外场能从 $-h\sum_{x\in I_\gamma}\sigma_x$ 变为其相反数。因此总能量差是
$$
-2J\ell+2h\sum_{x\in I_\gamma}\sigma_x.
$$
当圈内有正负相间的区域时，第二项并不一定非正。题设方块中有 $(m-2)^2$ 个正点、$4m-4$ 个负点，$\ell=4m$。总差为
$$
-8Jm+2h(m^2-8m+8),
$$
当 $h>0$ 固定、$m\to\infty$ 时最终为正；圈的边确实都被标记，因为负外壳的外侧全为正。原先在零外场，第二项恰好不存在，因此固定轮廓概率估计并未失效。这个例子只是检出了不能原封不动沿用的整圈翻转比，不是在比较正场与零场的磁化。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 自由边界有限盒的权重只依赖自旋乘积，所以翻转整个盒保持概率。任一固定的有限坐标集最终落在盒内，故其极限概率也满足翻转对称，特别是原点磁化为零。对 (4.4) 固定的任何区域，当它和邻接点都落在盒内时，重抽内部的条件规则还是 (4.1)，于是可像命题 4.6 那样将等式传给子列极限。低温的正、负边界态原点磁化分别严格正、严格负，均不同于这个对称极限。

若 $\mu^-$ 是 $\mu^+$ 的整体翻转，则 $\tfrac12(\mu^++\mu^-)$ 也在整体翻转下不变；(4.4) 对概率分布线性，所以它同样是 Gibbs 态。这里没有证明对称 Gibbs 态唯一，也没有分解所有 Gibbs 态，所以单靠本章不能识别自由边界极限是否正是这个等权混合。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 在 (5.2) 中，$v$ 是另外三个自旋之和乘 $K$，只可能取 $\pm K,\pm 3K$。当 $K>0$ 时分子固定，分母在 $|v|=K$ 最小。取 $v=K$，变动为 $\tfrac12(\tanh(2K)-\tanh0)=\tfrac12\tanh(2K)$。$K=0$ 时每一图案都只有零变动，公式仍正确。故分歧向邻居传播的总系数可取 $2\tanh(2K)$，于是
$$
2\tanh(2K)<1\quad\Longleftrightarrow\quad K<\tfrac14\log 3
$$
就足以唯一。它比 $4\tanh K<1$ 更宽一些，因为对 $K>0$ 有 $\tanh(2K)=2\tanh K/(1+\tanh^2 K)$，但仍只是一条充分条件。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 从原点到 $y$ 的最短步数是 $N+1$，且唯一的最短路是一直沿正横向前进；它确实到终点才第一次出盒，给出项 $\kappa^{N+1}$。由于方格图是二分的，同一对首尾之间的所有步行长度同奇偶，次短可能长度至少是 $N+3$。长为 $N+3+2j$ 的候选步行有至多 $4^{N+3+2j}$ 条，不必再检查它是否第一次到终点才出盒。于是由 (5.7)，其余各项总和至多
$$
\sum_{j\ge0}(4\kappa)^{N+3+2j}=\frac{\alpha^{N+3}}{1-\alpha^2}.
$$
将唯一的最短路与较长路分开，就得到题中的界。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 用 (5.2) 时将变动的那条键的强度换成 $K_{\mathrm h}$ 或 $K_{\mathrm v}$，其余键仍组成背景场 $v$；分母的估计不变。因此 (5.6) 的四个权变成水平各 $\kappa_{\mathrm h}$、竖直各 $\kappa_{\mathrm v}$，总和 $\alpha_0$。同样的逐层归纳给任意盒外条件下的 $\alpha_0^{\operatorname{dist}_1(x,\Lambda^c)}$ 界，混合和取大盒可像定理 5.3 那样证明唯一性。

设 $u(x)=e^{-\theta(L_*-x_1)}$，外部没有分歧时 $d_x=0\le u(x)$；有分歧时 $x_1\ge L_*$，故 $d_x=1\le u(x)$。对内部 $x$，其加权邻居和为
$$
(2\kappa_{\mathrm h}\cosh\theta+2\kappa_{\mathrm v})u(x)\le u(x).
$$
从分歧不等式减去该上界，得 $d_x-u(x)$ 不超过四邻居的加权差和。若 $d-u$ 在内部的最大值 $M$ 是正的，所有邻居的差都不超过 $M$，故在取最大点有 $M\le\alpha_0 M<M$，矛盾。因此 $d_x\le u(x)$。这是利用分歧来源只在一侧的额外信息。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 记 $D_{\mathrm{now}}$ 为当前两盒的分歧总数，$n=|\Lambda|$。随机删去更新格点上的旧分歧，其期望为 $D_{\mathrm{now}}/n$。加回新分歧，按 (5.3) 其期望不超过
$$
\frac{\kappa}{n}\sum_{x\in\Lambda}\sum_{y\sim x,\ y\in\Lambda}
\mathbf 1_{\{\sigma_y\ne\tau_y\}}
\le\frac{4\kappa}{n}D_{\mathrm{now}},
$$
因为同一边界没有外部差，且任一内部 $y$ 至多被四个格点计入。因此下一步条件均值至多为 $[1-(1-\alpha)/n]D_{\mathrm{now}}$。迭代并用初始分歧数至多 $n$，得到 $m$ 步后的平均分歧不超过 $n[1-(1-\alpha)/n]^m$。一条链从 Gibbs 分布出发始终保持该分布，而两盒整体不同的概率不超过平均分歧数，所以总变差至多
$$
\min\!\left\{1,\ n e^{-m(1-\alpha)/n}\right\}.
$$
上界里的 $m$ 是单点更新次数，而不是扫完整个盒子的轮数。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 零场唯一态下 $\mathbb E_\mu\sigma_x=0$，且 $\operatorname{Var}_\mu(\sigma_x)=1$。对协方差求和时，对每个 $x$，与它距离恰为 $r\ge1$ 的全格点共 $4r$ 个，因此观察集 $\Lambda$ 中这类点数不超过 $4r$。由 (5.8)，
$$
\operatorname{Var}_\mu(\bar\sigma_\Lambda)
\le\frac{|\Lambda|}{|\Lambda|^2}
\left(1+\sum_{r\ge1}4r\alpha^r\right)
=\frac{1+4\alpha/(1-\alpha)^2}{|\Lambda|}.
$$
切比雪夫不等式给出对任意固定 $\varepsilon>0$，
$\mu(|\bar\sigma_\Lambda|\ge\varepsilon)\le[1+4\alpha/(1-\alpha)^2]/(\varepsilon^2|\Lambda|)$，趋于零。这是在同一个无限体积态里测量越来越多的格点，不是为每个 $\Lambda$ 另选边界。

</div>


## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 一边打开时两点同簇，权重是 $2p$；闭边时各自成簇，权重是 $4(1-p)$。所以连接概率为 $p/(2-p)$。代入 $p=1-e^{-2K}$，得 $(1-e^{-2K})/(1+e^{-2K})=\tanh K$。由 (6.3) 即是相关性。$K=0$ 时边不可能打开，相关性为零，与两个独立等概率符号一致。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 树的每个开边子图是森林，因此 $k(A)=|V|-|A|$。权重 $p^{|A|}(1-p)^{|E|-|A|}q^{k(A)}$ 去掉共同的 $q^{|V|}$ 后就是 $\prod_{e\in A}(p/q)\prod_{e\notin A}(1-p)$，逐边归一化可见彼此独立，且实际开边概率为 $p/(p+q(1-p))$。若 $q=2$，两点之间唯一简单路共有 $d$ 边，连通等价于它们全开，所以相关性为 $(p/(2-p))^d$；均匀强度 $K$ 下就是 $(\tanh K)^d$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** $B$ 只有一个顶点，识别它没有改变分量数，所以开边边际仍是同一棵树上的自由边界边际。练习 6.2 的逐边分解也适用于不同时的 $p_i$，两边开率分别为 $h_i=p_i/(2-p_i)$ 且独立。$z$ 免于任何随机着色，均值为 $1$；$y$ 与 $z$ 连通只需第二边开，均值为 $h_2$；而 $x$ 需两边全开，均值为 $h_1h_2$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 固定 $z$ 的符号没有改变簇分布，所以另两个点分别以概率 $3/7$ 与 $z$ 连通，均值都是 $3/7$。给定簇图，另两点在同簇则乘积为 $1$，在异簇时至少一个簇未固定、符号仍有独立零均值，故乘积条件均值为零。于是乘积均值也等于连通概率 $3/7$。利用 $\mathbf1_{\{\sigma_x=\sigma_y\}}=(1+\sigma_x\sigma_y)/2$ 得相同符号概率为 $5/7$，不必知道四个联合概率的全部表格。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 对任一着色，逐边求和的因子为 $1$（同色）或 $1-p_e=e^{-\beta_e}$（异色），即 $e^{-\beta_e}e^{\beta_e\mathbf1_{\{\sigma_x=\sigma_y\}}}$，共同因子归一后消失。固定开边则每个分量有 $Q$ 个同等选择，导出 $Q^{k(A)}$。同簇时两点必同色，异簇时独立均匀取色，同色概率为 $1/Q$。故总概率为 $1/Q+(1-1/Q)\phi_{p,Q}(x\leftrightarrow y)$。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 若 $q=1$，$q^{k(A)}=1$，所以随机簇分布就是独立参数 $p$。又 $h(p,1)=p$，比较的左右都相同。由 (7.3)，$p^*/(1-p^*)=(1-p)/p$，所以 $p^*=1-p$，恰是把独立的闭边改成开的概率。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 另外三边全开时，它们绕过 $e$ 将两个端点连通，因此条件开率为 $p=1/2$。只有两边开时，绕行路至少缺一段，端点不连通；由引理 7.1，条件开率为 $(1/2)/(1/2+3/2)=1/4$。虽然两者使用相同的单边参数 $p$，第二种打开会减少一个簇，故有额外的 $1/3$ 开闭权重因子。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 唯一简单路长 $d$，所以两份独立图的连通概率分别为 $h(p,2)^d$ 与 $p^d$，夹逼为 $h(p,2)^d\le\phi_{p,2}(x\leftrightarrow y)\le p^d$。练习 6.2 给原随机簇本身就是独立开率 $h(p,2)$，因此左侧恰好达到。对 $0<p<1$ 和 $d\ge1$，因 $h(p,2)<p$，右侧严格松一些。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 三角形有内部面与外部面，对偶是两点间三条平行边。由 $p=1/2,q=2$，对偶赔率是 $2$，所以 $p^*=2/3$。用赔率形式去掉共同的 $(1-p^*)^3$，对偶边数 $0,1,2,3$ 的总权重依次为 $4,12,24,16$：只要有一条边打开便仅有一个簇。因此全闭概率是 $4/56=1/14$。原图全开权重为 $2$，总权重 $28$，也等于 $1/14$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** $p_{\rm sd}=\sqrt2/(1+\sqrt2)$，所以 $e^{-2K}=1-p_{\rm sd}=1/(1+\sqrt2)$，即 $K=\tfrac12\log(1+\sqrt2)$。这只是使有限原对偶权重的边参数不变的数，没有给出无穷体积极限、自由和连线边界能否合并，也没有给出临界点上的连接行为。因此不能单凭此换算完成无穷正方格临界定理。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 只有一个负自旋时，左端贡献 $a$，中点贡献 $ab$，右端贡献 $b$。恰有两个负自旋时，按互补集合得到相同的系数。令 $c=a+b+ab$，于是
$$
P_G(z)=1+cz+cz^2+z^3=(1+z)[z^2+(c-1)z+1].
$$
由于 $0<c\le3$，有 $-1<c-1\le2$。若 $c<3$，二次因子的判别式为负，两根共轭且根积是 $1$，故各自模为 $1$。若 $c=3$，两根都为 $-1$。再加第一个因子的根 $-1$，即得到全部零点。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 展开得 $1+\alpha u+\beta v+\alpha\beta uv$，收缩为 $1+\alpha\beta z$。因 $|\alpha\beta|\le1$，在 $|z|<1$ 有 $|\alpha\beta z|<1$，故它不为零。直接代入 $u=v=z$ 则得 $1+(\alpha+\beta)z+\alpha\beta z^2$。一次项还混有“恰一个为负”的配置，二次项还把同一顶点的负自旋记了两遍。收缩丢掉不一致配置，又把一致的负配置只记一次，因而一般得到一次而不是二次多项式。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 令 $S_i=S\cap V(G_i)$。无互连边时，$\partial S$ 恰为两个子图的对应跨边的不交并，且 $z^{|S|}=z^{|S_1|}z^{|S_2|}$。按所有 $S_1,S_2$ 求和，凭分配律得到两多项式的乘积。每个孤立顶点的多项式是 $1+z$，于是 $-1$ 的重数至少为 $q$；其它连通块自己也可能有同一个根，不能把下界无条件当成等式。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** 两根为 $-a+\sqrt{a^2-1}$ 与 $-a-\sqrt{a^2-1}$。都为负实数，后一个的模为 $a+\sqrt{a^2-1}>1$，且根积为 $1$，所以前一个的模小于 $1$。引理 8.1 的关键差值 $(1-a^2)(1-|u|^2)$ 此时在 $|u|<1$ 为负，不能再说常数部分大于变量部分。事实上这一例已经在单位圆内产生一个根。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** $|e^{-2h_v}|=e^{-2\operatorname{Re}h_v}$。若场的实部全正，变量全进入开单位圆盘；若实部全负，变量全在圆外。这两种情况由定理 8.3 保证 $P_G\ne0$，而 (8.1) 的指数因子总不为零。对于单边 $a=1/2$，取 $u=1/2,\ v=-5/4$，有 $1+au=5/4$ 和 $a+u=1$，两部分刚好相消，且所取两变量分别在圆内、圆外。它们分别能由实部相反的复外场产生，故不能把场实部混号的情形当成已证无零。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** 无边时每个顶点各给因子 $1+z$，所以 $P_G(z)=(1+z)^N$，所有根均为 $-1$，$s_{G,r}=(-1)^r$。又 $\kappa_G=0$，故
$$
\Phi_G(h)=h+\log(1+e^{-2h})=\log(2\cosh h),\qquad
\Phi_G'(h)=\tanh h .
$$
将 $s_{G,r}=(-1)^r$ 代入 (9.1)，对数级数刚好是 $\log(1+z)$。代入磁化展开则给 $1+2\sum_{r\ge1}(-z)^r=(1-z)/(1+z)=\tanh h$，结果一致。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** 用 $\log(1+w)=w-w^2/2+O(w^3)$，有
$$
\tfrac12\log(1+2az+z^2)=az+(\tfrac12-a^2)z^2+O(z^3).
$$
从 (9.1) 的系数 $-s_{G,r}/r$ 读出 $s_{G,1}=-a,\ s_{G,2}=2a^2-1$。于是由 (9.2)，磁化为 $1-2az+2(2a^2-1)z^2+O(z^3)$。其中的归一化 $1/2$ 对应的是两个顶点；不除以它，读到的是总磁化的系数。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** 因 $|s_{G,r}|\le1$，压力余项至多
$$
\sum_{r\ge R+1}\frac{z^r}{r}
\le\frac{z^{R+1}}{(R+1)(1-z)}.
$$
磁化余项至多 $2\sum_{r\ge R+1}z^r=2z^{R+1}/(1-z)$。给定外场使 $z<1$，两界对图大小一致；若同时让 $h\to0^+$，这里的分母可能很小，不能保留同样的收敛保证。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** 写 $n=|V(G)|\ge1$。配分函数分解为 $Z_{G_\ell}(h)=Z_G(h)^\ell(2\cosh h)^{b_\ell}$。除以 $\ell n+b_\ell$ 后取对数压力，可见 $b_\ell=o(\ell)$ 使极限等于 $\Phi_G(h)=n^{-1}\log Z_G(h)$。根来自 $G$ 的固定有限根集或额外顶点的 $-1$，且 $P_G(1)>0$。故距离下界可取固定根集到 $1$ 的最短距离与 $2$ 的较小者，大于 $0$。模组数增长只反复增加这些固定位置的根的重数。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** $e^{i\pi/k_N}$ 是 $1+z^{k_N}$ 的一个根，随 $k_N\to\infty$ 趋向 $1$。对正实 $z$，
$$
0\le \frac1N\log(1+z^{k_N})
\le \frac{\log 2}{N}+\frac{k_N}N\max(0,\log z)\longrightarrow0 .
$$
另一因子的归一化对数为 $(1-k_N/N)\log(1+z)$，所以限值为 $\log(1+z)$，在 $1$ 附近实解析。第二个因子的根按重数为 $k_N$ 个，占比 $k_N/N\to0$。这说明从“存在逼近正轴的根”到“平均后的压力失去解析性”，还缺少对根分布的约束。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 分母 $1+t^4=17/16$。距离一的分子 $1/2+1/8=5/8$，故 $C_4(1)=10/17$；距离二的分子 $1/4+1/4=1/2$，故 $C_4(2)=8/17$。由于 $C_4(0)=1$、$C_4(3)=C_4(1)$，方差是 $(1+10/17+8/17+10/17)/4=45/68$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** $C_3(1)=C_3(2)=(1/3+1/9)/(1+1/27)=3/7$。方差为 $(1+6/7)/3=13/21$。此时围绕环的另一段长度仅为 $2$，关联分子额外有 $t^2$，且分母有周期归一化的 $1+t^3$；在无穷链的固定温度极限这两项才消失。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 写 $S=\sum_i\sigma_i$，把 $\mathbb E_h M_n$ 写为 $\sum_\sigma M_n(\sigma)e^{K\sum_i\sigma_i\sigma_{i+1}+hS}/Z(h)$。导数作用在分子上给 $\mathbb E_h(M_n S)$，作用于归一化分母产生减项 $\mathbb E_h M_n\,\mathbb E_h S$。而 $S=nM_n$，所以两项的差为 $n\operatorname{Var}_h(M_n)$。计算在任意实 $h$ 都合法，不要求均值为零；用零场对称性的只是把方差直接写成二阶矩时。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** $\xi=1$ 等价于 $\log(\tanh K)=-1$，故 $K=\operatorname{artanh}(e^{-1})=\tfrac12\log[(1+e^{-1})/(1-e^{-1})]$。$K>0$ 时 $\tanh K$ 严格增加，$\log(\tanh K)$ 从负值持续趋近于 $0$；负倒数便随 $K$ 严格增加。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 固定 $K$，$t<1$，(10.2) 分母有 $n$，另两个因子保持有界，方差趋零；随后 $K\to\infty$ 仍为零。固定 $n$ 先令 $K\to\infty$，把 (10.2) 中的 $(1-t^n)/(1-t)$ 化为 $1+t+\cdots+t^{n-1}$，其极限是 $n$；另因子 $(1+t)/(1+t^n)$ 趋于 $1$，所以方差趋 $1$。再让 $n\to\infty$ 仍是 $1$，两种顺序不交换。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 未条件化的三个偶数项分别为 $81/256,54/256,1/256$，总和 $136/256$。因此条件后的概率为 $81/136,54/136,1/136$，均值为 $2(54/136)+4(1/136)=112/136=14/17$。亦可将 $t=1/2$ 代入 (11.1) 检查。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** $K=0$ 时 $q=1/2,t=0$，由 $n\ge3$，(11.1) 给 $\mathbb EW=n/2$。独立公平边也有这个均值，但其总数为奇的概率是 $1/2$，而自旋环中该事件完全不可能。逐边均值相同不能推出联合独立。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 未条件化参数 $1$ 的 Poisson 变量为零的概率是 $e^{-1}$，偶数概率是 $(1+e^{-2})/2$，所以极限无畴壁概率是 $2e^{-1}/(1+e^{-2})=1/\cosh1$。均值按 (11.3) 为 $\tanh1$，低于未条件化的均值 $1$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** $s=1/2$ 时分子为 $2e^{-\lambda}$，除以 $1+e^{-2\lambda}$ 得 $1/\cosh\lambda$。若 $\lambda$ 较小，$\cosh\lambda=1+\lambda^2/2+O(\lambda^4)$，关联近于 $1$；若 $\lambda$ 较大，$\cosh\lambda$ 像 $\frac12e^\lambda$，对面点的关联随之接近零。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** $e^{-2K_n}=\lambda/n$，故 $q_n=\lambda/(n+\lambda)$，所以 $nq_n\to\lambda$。代入定理 11.3 得磁化方差趋于 $\tanh\lambda/\lambda$，在 $\lambda=1$ 时为 $\tanh1$。这既不同于固定温度后的零极限，也不同于固定环大小先趋零温的 $1$。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 格点权重写作 $2^N\sqrt{2/(\pi N)}\,A_{N,\alpha,z}(y_k)$。除以 $2^N N^{1/4}$ 后，系数为 $\sqrt{2/\pi}\,N^{-3/4}=(1/\sqrt{2\pi})\Delta_N$，所以整体是归一化后的 Riemann 和。每个权重的 $z$ 依赖为 $e^{z y_k}$，第 $r$ 次导数多乘 $y_k^r$。这也解释了 $r$ 次求导不改变整体网格常数。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 由偶性及整函数展开，$F_\alpha(it)=F_\alpha(0)-t^2F_\alpha''(0)/2+O(t^4)$，故归一化值是
$$
1-\frac{F_\alpha''(0)}{2F_\alpha(0)}t^2+O(t^4).
$$
对实 $t$ 它是实数；连续性和零处取一保证存在一个区间上的值大于 $1/2$，从而不穿零。不需要从二阶近似猜测第一个零点的位置。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** (12.3) 求一次导后在零处得 $M_4=3\alpha M_2+3M_0$。一般求 $r$ 次导并在零处评价，$zF_\alpha(z)$ 的贡献是 $rM_{r-1}$，故 $M_{r+3}=3\alpha M_{r+1}+3rM_{r-1}$。取 $r=3$ 得 $M_6=3\alpha M_4+9M_2$；取 $\alpha=0$ 时前一式给 $M_4/M_0=3$，与第三章在实临界点直接积分相符。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 对实零场，$\Xi_{N,\alpha}(z)/\Xi_{N,\alpha}(0)$ 是 $\mathbb E e^{z S_N/N^{3/4}}$。对数二阶导在零处为
$$
\frac{\Xi_{N,\alpha}''(0)}{\Xi_{N,\alpha}(0)}
-\left(\frac{\Xi_{N,\alpha}'(0)}{\Xi_{N,\alpha}(0)}\right)^2
=\frac{\operatorname{Var}(S_N)}{N^{3/2}}.
$$
有限和也是偶函数，第一阶导为零，所以由 (12.2) 得极限 $F_\alpha''(0)/F_\alpha(0)$。如需复对数，只需围绕零取一个单连通小圆盘，使函数在盘内无零，便可选以零处已知值为起点的解析分支。不要求对数在整个复平面定义。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 序列最终落在某个 $|\alpha_N|\le A,|z_N|\le B$ 内。定理 12.1 保证 $\Xi_{N,\alpha_N}^{(2)}(z_N)-F_{\alpha_N}''(z_N)/\sqrt{2\pi}$ 趋于零，即使两个参数都随 $N$ 走。积分里 $y^2e^{-y^4/12+\alpha_Ny^2/2+z_Ny}$ 逐点趋于目标被积项，并由 $y^2\exp(-y^4/12+A y^2/2+B|y|)$ 控制，故其积分也趋向 $F_\alpha''(z)$。逐点收敛只知在每个固定参数处最终误差小，不能给这一列移动参数统一的门槛。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** $a_N=1-4/\sqrt N$，$N>16$ 时 $a_N/N>0$，即整数 $N\ge17$ 即可。有限零点有 $|e^{-2b}|=1$，而它的模是 $e^{-2\operatorname{Re}b}$，所以 $\operatorname{Re}b=0$。因 $z=N^{3/4}b$ 只是乘正实数，$\operatorname{Re}z$ 同样为零。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 取不碰其他极限零点的小闭圆盘，并使边界模有正下界。局部一致收敛与 Rouché 定理给最终恰有二个零点，按重数计；有限圆定理又把它们放在盘内的虚轴段上。一个二重根和两个互异简单根都满足这个计数，故仅从当前论证不能断定二者互异。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 留出 $e^{-y^6/2}$ 可积尾，只需估计 $\sup_{r\ge0}(|z|r-r^6/2)$。令 $r=|z|^{1/5}u$，得上界 $C|z|^{6/5}$，故 $|J(z)|\le C'e^{C|z|^{6/5}}$。这是严格小于二次的对数增长界。若只有有限个零点，用同样的偶多项式除掉后取整对数，系数估计给只有可能的一阶项；偶性消掉它。因此 $J$ 必为多项式，但所有偶阶导数在零处均为严格正的积分，矛盾。这一论证没有有限 Lee–Yang 圆定理的输入，只给无穷多复零点，不由此定位它们在哪条轴上。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 下界来自轴上的闭线段 $i[0,t_{\alpha,1}-\varepsilon]$：极限函数模有正的最小值，一致收敛后有限缩放函数也没有零点，故第一个正虚根更高。上界来自以 $it_{\alpha,1}$ 为心、半径小于 $\varepsilon$ 的闭圆盘；选择边界避开零点，Rouché 定理给圆盘内部至少一个有限缩放根，且它在虚轴上，所以最小正根不高于它，严格低于上界。两个论证分别用「整段无零」与「包住一个极限根」。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 对 $n\ge2$，令
$$
Q_n(z)=\bigl(z^2+(1-1/n)^2\bigr)\bigl(z^2+(1+1/n)^2\bigr).
$$
其四个根 $\pm i(1-1/n),\ \pm i(1+1/n)$ 彼此不同，均在虚轴。系数收敛给局部一致极限 $(z^2+1)^2$，对应两个二重根。远离轴的闭小圆盘一直无根，极限在那里也不能突然多出零点（Rouché 论证）；而同在轴上的不同根可以从两边靠拢，简单性不会由局部一致收敛自动保留。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 写 $g(m)=\int_0^1(1-m^2t^2)^{-1}dt$，则 $g'(m)>0$ 对 $0<m<1$ 成立。在正根 $g(m_*)=a$ 处，由乘积求导得 $\Phi''(m_*)=-m_*g'(m_*)<0$。如果峰在零点，乘积中该项为零，且 $a-g(0)=a-1$ 不能自动删去；特别在临界 $a=1$ 时二次项确实为零。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** $a=g(m_*)$ 严格递增且在 $m_*\uparrow1$ 时趋向无穷，故 $a\to\infty$ 当且仅当 $m_*\to1$。由反双曲正切的对数式，$a(1-m_*^2)=\frac{1-m_*^2}{2m_*}\log\frac{1+m_*}{1-m_*}\to0$，因为小正数乘其对数趋于零。因此前因子 $2/\sqrt{1-a(1-m_*^2)}$ 趋于 $2$。这是两个极限按所给次序取出的结论。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** $N$ 奇时 $S_N$ 为奇数，不可能零，有限盒中相的两种概率就相等。$N$ 偶时可以零，但 $\Phi(0)<\Phi_*$，熵界和定理的配分前因子给 $\mathbb P(M_N=0)\le C e^{-N(\Phi_*-\Phi(0))}$。所以给零任选标记只改变指数小的质量；把它归正只使正相多出这一点。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 不紧。取例如 $M_N<-m_*/2$，其概率趋于 $1/2$，在此事件上 $\sqrt N(M_N-m_*)\le-3m_*\sqrt N/2$，会离开任意固定有界区间。正相自身的高斯极限不能修补这一整半边的逃逸。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 对任一固定的非空事件 $A$，在对应有限加权和的比值上求导，得 $\partial_b\mathbb E_b[M_N\mid A]=N\operatorname{Var}_b(M_N\mid A)$。全样本方差趋于 $m_*^2$，故响应为 $Nm_*^2+o(N)$。取 $A=\{M_N\ge0\}$ 时，$N$ 倍方差正是 $Y_N$ 的条件方差，收敛到 $1/\kappa_*$，故响应为 $1/\kappa_*+o(1)$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 正负相权重比为 $e^{2cm_*}$，要使正相概率为 $0.9$，比值须为 $9$，即 $c=(\log9)/(2m_*)$，所以取 $b=c/N$。$c>0$ 确实偏爱正磁化，负场则交换两相。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 极限响应是 $m_*^2/\cosh^2(cm_*)$，其峰值 $m_*^2$ 在 $c=0$。半高需 $\cosh(cm_*)=\sqrt2$，故 $c=\pm\operatorname{arcosh}(\sqrt2)/m_*$。相应的两场位置相距 $2\operatorname{arcosh}(\sqrt2)/(N m_*)$；这是极限轮廓给出的场宽尺度。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 两构型的权为 $e^{Na/2\pm Nb}$，其和是 $2e^{Na/2}\cosh(Nb)$。最近零点为 $b=\pm i\pi/(2N)$。前一章已说明 $a\to\infty$ 时 $m_*\to1$，因此先固定 $a$ 取大盒极限、再令 $a$ 增大，也得到比例常数 $\pm i\pi/2$。在有限 $a$ 下，拿全同向配置代替真实两峰会误用 $m_*=1$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** 写 $c_N=Nb_N$。零场下 $M_N\ge m_*/2$ 的概率最终至少 $1/3$，故换权分母 $\mathbb E_0 e^{c_N M_N}\ge e^{c_N m_*/2}/3$。$M_N\le0$ 的换权分子不超过 $1$，所以负半区概率趋零。对任意剔除两个峰小邻域的闭集，零场概率由第二章最多为多项式乘 $e^{-\delta N}$（适当重命名 $\delta>0$）。换权分子至多再乘 $e^{c_N}$；因 $c_N=o(N)$，除以上述分母后仍趋零。仅余正峰附近，令其大小任意缩小即得结论。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 因 $|M_N|\le1$，当 $c_N=Nb_N\to0$ 时，$e^{c_NM_N}\to1$ 对所有磁化一致，期望也趋于一。两个分布的归一密度比便一致趋一，所以任意事件的概率差一致趋零。并不矛盾：此处场消失比 $1/N$ 快，而选相要求它作用在整个系统上的偏向不消失（若要完全选定，偏向还需趋于无穷）。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解 16.1。** 写 $v=p(t^2/2+t^4/24+t^6/720)+O(t^8)$，将 $\ell_p=v-v^2/2+v^3/3+O(t^8)$ 展开。二、四、六次系数分别为 $p/2,\ p/24-p^2/8,\ p/720-p^2/48+p^3/24$，整理即得式（16.2）。在 $p=1/3$，四次系数为零，六次系数为 $(-2/9)/720=-1/3240$，所以补掉二次项后首项确为负六次。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解 16.2。** 此时 $\ell_1(t)=\log\cosh t$，所以非零峰满足 $\tanh t_J=t_J/J$。当 $J\downarrow1$，$t_J\downarrow0$，而 $\tanh t/t=1-t^2/3+O(t^4)$，故 $t_J^2\sim3(1-1/J)\sim3(J-1)$。正峰 $t_J$ 与磁化值 $t_J/J$ 都渐近于 $\sqrt{3(J-1)}$；它们只在这个极限归一化中相同，并非一般参数下相等。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解 16.3。** 两个偶级数的常数项都为一。对 $t^{2k}$（$k\ge1$），左侧系数是 $1/(2k+1)!$，右侧是 $1/[3(2k)!]$。前者不大于后者，且 $k\ge2$ 时严格小。因此 $t>0$ 有 $\sinh t/t<(2+\cosh t)/3$，即 $\ell_{1/3}'(t)/t<1/3$。在 $J=3$，$\Phi'(t)=\ell_{1/3}'(t)-t/3<0$ 对正半轴成立，偶性保证零点为唯一全局峰。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解 16.4。** 代 $p=1/4$，$H_p(t)=1/4+t^2/192+O(t^4)$，故最大值大于 $1/4$，所以 $J_{\rm coex}<4$。共存的非零峰与原点同高，且为内部平稳点，给
$$
\ell_p(t_*)=t_*^2/(2J_{\rm coex}),\qquad
\ell_p'(t_*)=t_*/J_{\rm coex}.
$$
两式也可合并为 $t_*\ell_p'(t_*)=2\ell_p(t_*)$。零点二阶导数是 $p-1/J_{\rm coex}<0$，所以仍是严格局部极大点，虽然已经不是唯一全局极大点。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解 16.5。** 若 $J\le1/p$，由命题 16.1，$S_N/N$ 依概率趋零；由于绝对值被一控制，期望也趋零。若 $J>1/p$，$|S_N/N|$ 依概率趋到 $t_J/J$，同样因有界得期望趋 $t_J/J$。对有符号变量，任意弱极限都支撑于 $\{\pm t_J/J\}$；有限 $N$ 的全体自旋同时取反不改概率，故极限保持对称，两点各权重 $1/2$。紧支撑与极限唯一性给全序列弱收敛到这个两点混合。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解 17.1。** 令 $a=9/40$。由代换 $u=ax^6$，
$$
\int_{\mathbb R}x^{2k}e^{-ax^6}\,dx=\frac13\,a^{-(2k+1)/6}\Gamma((2k+1)/6).
$$
取 $k=1$ 与 $k=0$ 的比得 $a^{-1/3}\Gamma(1/2)/\Gamma(1/6)$。在此参数下有限系统对称，$\mathbb E X_N=0$，而定理 17.1 给二阶矩收敛，所以该数也是 $\operatorname{Var}(S_N)/N^{5/3}$ 的极限。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解 17.2。** 将不含 $\gamma$ 的偶权记为 $w(x)>0$。当 $\gamma>0$，均值的分子为
$$
\int_0^\infty xw(x)\bigl(e^{\gamma x}-e^{-\gamma x}\bigr)\,dx>0,
$$
分母也正。对于 $\gamma$ 的任一紧区间，负六次项控制 $|x|$ 固定幂乘上线性指数，故可逐次在积分号下求导。归一化常数 $\mathcal Z$ 满足 $\mathbb E_\gamma X=(\log\mathcal Z)'$，再求导得到 $\mathcal Z''/\mathcal Z-(\mathcal Z'/\mathcal Z)^2=\operatorname{Var}_\gamma X$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解 17.3。** 指数是 $A x^4-Cx^6$，其中 $A=-27\alpha/8>0$、$C=9/40>0$。在 $x>0$ 时其导数为 $x^3(4A-6Cx^2)$，从正变负恰一次，故最高峰是 $x=\pm\sqrt{2A/(3C)}=\pm\sqrt{-10\alpha}$，高度严格高于原点。若 $\alpha=0$，指数为 $-Cx^6$，只有零点为最高峰。双峰在 $\alpha\uparrow0$ 时连续靠合。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解 17.4。** 设 $\varepsilon=N^{-1/3}$，则 $J_N=3(1+3\alpha\varepsilon-3b\varepsilon^2)^{-1}$。用倒数展开，
$$
J_N=3-9\alpha\varepsilon+(27\alpha^2+9b)\varepsilon^2+O(\varepsilon^3).
$$
若另取 $J_N=3+d\varepsilon^2$，则 $J_N^{-1}=1/3-d\varepsilon^2/9+O(\varepsilon^4)$，故对应的二次参数 $(p_N-J_N^{-1})\varepsilon^{-2}=\alpha/\varepsilon+d/9+O(\varepsilon^2)$。当 $\alpha\ne0$，其绝对值发散，不能直接用式（17.2）的固定 $b$ 极限。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解 17.5。** 辅助变量有精确耦合 $Y_N=J_N X_N+N^{1/6}h_N+\sqrt{J_N}N^{-1/3}G$。独立标准正态 $G$ 与 $X_N$ 的协方差为零，而确定性移项不影响方差。因此
$$
\operatorname{Var}(Y_N)=J_N^2\operatorname{Var}(X_N)+J_N N^{-2/3}.
$$
均值却会保留移项：$\mathbb E Y_N=J_N\mathbb E X_N+N^{1/6}h_N$。只有 $h_N=0$ 时才是精确的纯比例；本章窗口中这项趋零，但有限 $N$ 时不能将它当成恒等的零。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1。** 把（16.2）中的 $t^2,t^4,t^6$ 换为 $x,x^2,x^3$，再乘 $2/x$，得到（18.1）。一次项系数 $p(1-3p)/12$ 在 $p=1/3$ 为零，其导数 $(1-6p)/12$ 在该点为 $-1/12$。二次项系数在该点为 $-1/1620$，所以 $K_{xx}(1/3,0)=-1/810$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2。** 隐函数定理给根 $x_*=O(\delta)$，故驻点方程中的余项统一为 $O(\delta^2)$，得到 $x_*=(810/12)\delta+O(\delta^2)=(135/2)\delta+O(\delta^2)$。再代入 $K_p(x_*)-p$：一次项给 $(45/8)\delta^2$，二次项给 $-(45/16)\delta^2$，其他项合计 $O(\delta^3)$。相加为 $(45/16)\delta^2+O(\delta^3)$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3。** $\kappa_0=(45/16)\delta^2+O(\delta^3)$。将 $x_*=(135/2)\delta+O(\delta^2)$、$K_p''(x_*)=-1/810+O(\delta)$ 代入 $-2x_*^2K_p''(x_*)$，给 $\kappa_1=(45/4)\delta^2+O(\delta^3)$，故比值趋四。另一方面
$$
p^{-1}-J_*=\frac{a_*-p}{pa_*}\sim \frac{405}{16}\delta^2 ,
$$
因为 $p,a_*\to1/3$。共存位置与零峰失稳位置二者之差虽小，但在这里有严格的二阶尺度。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4。** 在固定 $p$ 的共存点，三峰非退化，故各有延续的可微驻点分支；邻域之外的势有固定负间隔（并用高斯尾处理无穷远），没有新峰能在足够近的参数处追上。中央分支仍是 $t=0$，峰高常为零；两侧峰因对称同高。在驻点对 $J$ 求峰高导数，$t$ 的导数项消失，剩 $t^2/(2J^2)$，在 $J_*$ 对侧峰严格正。因此左边最大值仍是中央峰，右边由侧峰给出。左右导数分别为 $0$ 和 $t_*^2/(2J_*^2)=m_*^2/2$，跳量主项为 $(15/4)\delta$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5。** 令 $w=t_0^2>0$。用 $P(t_0)=P'(t_0)=0$ 得 $a/2+bw/4-cw^2/6=0$ 和 $a+bw-cw^2=0$。两式消去 $a$，得 $w=3b/(4c)$、$a=-3b^2/(16c)$。代回有 $P(t)=-(c/6)t^2(t^2-w)^2$，故所找的三峰确为全局最大值。原点曲率大小为 $3b^2/(16c)$，侧峰的二阶导数为 $2w(b-2cw)=-3b^2/(4c)$，所以侧峰曲率大小为中央的四倍。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1。** 固定 $p$ 时三权重是 $B_0/(B_0+2B_1), B_1/(B_0+2B_1), B_1/(B_0+2B_1)$。先取该弱极限、再令 $p\uparrow1/3$，由 $\kappa_1/\kappa_0\to4$ 得 $B_1/B_0\to1/2$，故按原标签的权重趋于 $1/2,1/4,1/4$。但 $m_*\to0$，三个磁化位置最终合并到零，未缩放磁化的最终弱极限是零点单点质量。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2。** 所求条件是 $B_0=2B_1e^{-\eta t_*^2/2}$，故
$$
\eta=\frac{2}{t_*^2}\log\frac{2B_1}{B_0}
=\frac{2}{t_*^2}\log\left(2\sqrt{\frac{\kappa_0}{\kappa_1}}\right).
$$
这正令 $b=1$，所以配分比的极限函数在 $z=i(2j+1)\pi$ 有二重零点。这里的等权是中央峰对两个侧峰的合计，不是三峰各占三分之一。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3。** 设 $C=B_1e^{-\eta t_*^2/2}$。正峰与负峰的权重比为 $e^{2\gamma m_*}$（公共分母和 $C$ 抵消）。极限平均磁化为
$$
m_*\frac{2C\sinh(\gamma m_*)}{B_0+2C\cosh(\gamma m_*)}.
$$
所有分母因子正且 $m_*>0$，所以正场给正的平均磁化，负场给负的平均磁化；无场时两个侧峰互相抵消。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4。** 当 $b=1/2$，$\arccos(-1/2)=2\pi/3$，最靠近零的是 $\gamma=\pm 2\pi i/(3m_*)$。当 $b=2$，实部的绝对值固定为 $\log(2+\sqrt3)/m_*$，而虚部绝对值取最小的 $\pi/m_*$ 给最近的一组四点，分别为
$$
\gamma=\frac{\pm\log(2+\sqrt3)\ \pm i\pi}{m_*}
$$
（两个符号独立）。第一组全在虚轴，第二组全有非零实部。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5。** 写 $z=i\pi+w$，则 $\cosh z=-\cosh w$。加 $\epsilon$ 时方程化为 $\cosh w=1+\epsilon$，两个邻近根为实的 $w=\pm\operatorname{arcosh}(1+\epsilon)\sim\pm\sqrt{2\epsilon}$，使 $z$ 离开虚轴。减 $\epsilon$ 时化为 $\cosh w=1-\epsilon$，两个根为 $w=\pm i\arccos(1-\epsilon)\sim\pm i\sqrt{2\epsilon}$，仍在虚轴。未加扰动时是二重根。两种一致趋零的改动都可使它分成两个简单根，方向却不同；Rouché 定理只保证总重数为二。

</div>

## 第二十章　偶子图展开与 Ising 两点函数的路径界

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

环的任一顶点至多有两条边可选；若某条边选进偶子图，随后在相邻顶点必须选进其另一条边，传播一圈得到整环。所以 $W_\varnothing=1+t^L$。边界为两给定顶点的边集有两种：长度为 $d$ 的一条弧，以及它在整环中的补弧。确实，从该顶点的一条入射边开始，直到另一端点之前度数必须为偶，选边状态被强制延续。故
$$
Z=2^L(\cosh K)^L(1+t^L),\qquad
\langle\sigma_a\sigma_b\rangle=\frac{t^d+t^{L-d}}{1+t^L}.
$$

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

对删边 $e$ 的任一侧顶点集 $V_e$，将 $(V,A)$ 的度数在 $V_e$ 上求和。内部边计两次，只有 $e$ 可能恰数一次。因此 $e\in A$ 当且仅当 $|U\cap V_e|$ 为奇数。因 $|U|$ 偶，两侧给出的判断相同，这证明至多有一个 $A$。

按此条件实际选边。检查一个顶点 $z$：删掉 $z$ 后，各条相邻边远离 $z$ 的侧集把 $V\setminus\{z\}$ 分割。故选中的相邻边数模二等于 $|U\setminus\{z\}|$ 的奇偶，也就是 $\mathbf1_{\{z\in U\}}$，证明选出的 $A$ 满足要求。$U=\varnothing$ 时只有空集。在三叶星形树取 $U$ 为全部四点，每条边的叶侧恰含一个点，三边全选，所以平均为三个 $t_e$ 的乘积。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

$K_4$ 的顶点度数至多为三，在偶子图中只能取度数 $0$ 或 $2$，故每个非空分量是一个简单环。四顶点不足以放两个不交的环。三角形由三个顶点决定，有 $\binom43=4$ 个；通过全部四顶点的环按起点与反向去重有 $(4-1)!/2=3$ 个。因此
$$
Z=16(\cosh K)^6W(t),\qquad W(t)=1+4t^3+3t^4 .
$$
对共同耦合求导时，$\partial_K\log Z=\sum_{\{i,j\}\in E}\langle\sigma_i\sigma_j\rangle$。图与共同权重对所有边对称，六项相同，故每项为
$$
t+\frac{(1-t^2)W'(t)}{6W(t)}
=t+\frac{2t^2(1+t)(1-t^2)}{1+4t^3+3t^4}.
$$

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

偶子图中空集权重为 $1$，整三角形只含一条负边，权重为 $-t^3$。两点分子一项来自负的直接边，另一项来自绕过第三点的两条正边。因此
$$
\langle\sigma_a\sigma_b\rangle=\frac{-t+t^2}{1-t^3}=-\frac{t}{1+t+t^2}<0.
$$
分子有抵消，删去对求和范围的限制不再必然使带符号的权重和增大。若把直接边的绝对值 $t$ 当作路径正权下界，就会得到与负相关矛盾的结论。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

同一行内的直路给 $h^d$ 的下界。矩形网格的最大度数至多为四，距离为 $d$，令 $t_*=\max(h,v)$，由（20.3）可取上界
$$
\frac{4t_*(3t_*)^{d-1}}{1-3t_*}.
$$
它只用局部度数与距离，与矩形顶点数无关。任何两点间路径净向右移动 $d$ 格，水平边至少 $d$ 条；若有竖直绕行，因首尾同高度，至少有两条竖直边。故绕行路权重至多 $h^d v^2 < h^d$，不能改善基于一条路径的这个下界。

</div>

## 第二十一章　环面 Ising 的四个周回扇区与温度对偶

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

完整水平行恰穿水平缝一次，不穿竖直缝，标签为 $(1,0)$；完整竖直列的标签为 $(0,1)$。小格若跨某缝，必经过该方向的两条平行边，奇偶仍为零，所以小格边界及空边集标签都为 $(0,0)$。双扭转的符号是 $(-1)^{h_{\mathrm h}+h_{\mathrm v}}$，依次为 $-1,-1,+1,+1$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

两条相邻的水平缝夹着一列顶点。把这列中所有自旋同时翻转，其他自旋不变。对跨越任一条缝的水平边，恰翻转一个端点，所以 $\sigma_u\sigma_v$ 改号；对列内的竖直边则两个端点都被翻转，乘积不变，列外的边也不变。移动扭转符号恰恰使旧缝、新缝上的耦合各改号一次。因此每条边的 $\eta_e\sigma_u\sigma_v$ 在把自旋和扭转同时按此变换后都不变。自旋翻转是双射，配置权重与配分函数一一对应。竖直方向已有的扭转也不受影响。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

对（21.1）两边乘 $(-1)^{a\cdot h}$，对四个 $a$ 求和。若求和中的原标签为 $k=h$，四项符号全为正；若 $k\ne h$，翻转 $a$ 中与 $h+k$ 的非零坐标对应的位，把四项两两抵消。故
$$
W_h=\frac{1}{4 A(K)}\sum_{a\in\{0,1\}^2}(-1)^{a\cdot h}Z_a(K).
$$
取 $h=(1,1)$ 得 $(Z_{(0,0)}-Z_{(1,0)}-Z_{(0,1)}+Z_{(1,1)})/(4A(K))$。因四个字符独立，四组带符号读数足以确定四个权重和，但通常不能恢复某一类中单个子图的身份。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

各向同性下，自对偶方程是 $\sinh^2(2K)=1$。$K>0$ 因此 $\sinh(2K)=1$，即 $e^{2K}-e^{-2K}=2$。乘以 $e^{2K}$ 后解二次式，取唯一正根 $e^{2K}=1+\sqrt2$。故
$$
K=\tfrac12\log(1+\sqrt2).
$$
此时 $C(K)=1$、原对偶图的相同扭转扇区配分函数相等。取（21.5）中 $a=(0,0)$ 的行得 $2Z_{(0,0)}=\sum_b Z_b$，移项即（21.6）。每个有限体积配分函数都是正实指数的非空有限和，都严格为正。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

有限偶子图能拆成不共边的闭合游走：沿还没使用的相邻边走，偶数度保证没有在不同于起点的顶点被迫停下；取一圈出来后余图仍是偶图，反复进行。把每条游走提到无限方格，横、竖位移分别为 $m$ 与 $n$ 的整数倍。相应整数的奇偶等于这条游走对两个缝的穿越奇偶，因为经过缝的顺向、逆向计数之差给整圈数，模二时减法等于加法。

若子图的水平标签为 $1$，至少一条游走有奇数水平圈，故至少有 $m$ 条水平边。竖直标签为 $1$ 同样强制至少 $n$ 条竖直边。要在 $h=(1,0)$ 时以恰好 $m$ 条边达到下界，全部边必须是水平边。每一行在偶度约束下要么整行入选，要么全不选，故正好选择一整行，有 $n$ 种。对竖直扇区同理。因此
$$
W_{(1,0)}=n x^m+O(x^{m+1}),\qquad
W_{(0,1)}=m x^n+O(x^{n+1}).
$$
当两位标签均为 $1$，两个方向的边数下界同时成立，而两类边互不相交，所以任何出现的项都至少是 $x^{m+n}$ 次。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

$q=3,Q=2$，所以 $\beta_c=4\log2$，三个非均匀共存点是 $(2/3,1/6,1/6)$ 的三个置换。大、小坐标的比为四，差为 $1/2$，故 $\log b-\log a=\log4=2\log2=\beta_c(b-a)$，恰为约束乘子条件。均匀点自然也满足所有坐标梯度相等。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$q=4,Q=3$，故 $\beta_c=3\log3$。有序点的大坐标为 $3/4$，其余三个均为 $1/12$。均匀点的平方和为 $1/4$，有序点平方和为 $9/16+3/144=7/12$，差为 $1/3$。由于极限对数配分函数斜率等于平方和的一半，斜率从 $1/8$ 跳到 $7/24$，跳跃值为 $1/6$，与通式 $(q-2)^2/(2q(q-1))$ 一致。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

约束切空间是 $V=\{z:\sum_i z_i=0\}$，非约束 Hessian 为 $\operatorname{diag}(1/x_i-\beta)$。在均匀点各个对角元皆为 $q-\beta$，作为二次型限制给 $(q-\beta)\sum_i z_i^2$。均匀点是驻点，若 $\beta<q$ Hessian 在切空间正定，故由 Taylor 展开为严格局部极小；若 $\beta>q$ 任取非零切向量二次项为负，可沿它小量移动而降低自由能，故不是局部极小。定理 22.4 已给 $\beta_c<q$，所以存在 $\beta_c<\beta<q$ 的区间，在其中均匀点仍局部极小却已经不是全局极小。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

均匀点的熵项为 $-\log 3$，平方和为 $1/3$。有序试向量的熵项为 $(2/3)\log(2/3)+(1/3)\log(1/6)=-\log3+\frac13\log2$，平方和 $4/9+2/36=1/2$。所以有序点减去均匀点的自由能差为 $\frac13\log2-\frac{\beta}{2}(1/2-1/3)=\frac13\log2-\beta/12$，交点 $\beta=4\log2$，即定理 22.4 中的精确温度参数。单凭试向量交点本身还不够证明全局相变，正文所证的极小形状与单参数分支分类补齐了那一步。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

$\beta=0$ 时 $F_0(x)=\sum_i x_i\log x_i$。函数 $s\mapsto s\log s$ 在 $[0,1]$ 上严格凸（内点二阶导数 $1/s>0$，跨零处也由连续性与严格凸弦界得到），故 Jensen 不等式给 $\sum_i x_i\log x_i\ge q(1/q)\log(1/q)=-\log q$，且只在各 $x_i$ 相同时取等。于是唯一极小点为均匀点，(22.3) 极限为 $\log q$。这还可用 $Z_N(0)=q^N$ 直接核对，因为无权重偏置时共有 $q^N$ 个标签序列。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

$q=3,Q=2,\beta_c=4\log2$，故 $D=3-4\log2>0$、$E=6-4\log2>0$。均匀相的坐标 Hessian 行列式为 $3D^2$，每个有序相为 $3DE$。由 (23.6) 无偏置时的概率比 $L_3=\sqrt{2D/E}$；三个有序相权重各为 $L_3/(1+3L_3)$，均匀相权重为 $1/(1+3L_3)$，因 $L_3<1$ 一有序相概率确小于均匀相。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

$q=3$ 时 $\Delta S=(3-2)^2/(3\cdot2)=1/6$。每有序相相对于均匀相权重为 $L_3 e^{\tau/12}$，所以全部三个有序相的合计权重与均匀相相等，当且仅当 $3L_3e^{\tau/12}=1$，即
$$
 \tau=-12\log(3L_3),\qquad
 L_3=\sqrt{\frac{2(3-4\log2)}{6-4\log2}} .
$$
这对应 $\beta_N=\beta_c+\tau/N$ 的具体有限样本窗口，而非改变极限临界点 $\beta_c$ 的定义。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

两有序点具有相同的平方和、熵前因子与 Hessian 行列式，所以 $\tau$ 因子以及 $C(v^{(i)})$ 都消去，权重比为 $\exp(h^\mathsf T(v^{(1)}-v^{(2)}))$。在第一个坐标，$v^{(1)}$ 是大分量 $Q/q$，$v^{(2)}$ 是小分量 $1/(qQ)$，差为 $(Q^2-1)/(qQ)=(Q-1)/Q$。故所求比为 $\exp(H(q-2)/(q-1))$。正 $H$ 使颜色一对应有序相的权重更大。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

均匀点的坐标 Hessian 为 $D(I+\mathbf1\mathbf1^\mathsf T)$。由于 $\mathbf1$ 长度平方为 $q-1$，直接相乘验证其逆为
$$
 \frac1D\left(I-\frac1q\mathbf1\mathbf1^\mathsf T\right).
$$
所以由定理 23.2，这就是前 $q-1$ 个坐标的条件协方差。任何前 $q-1$ 个单独颜色的条件方差为 $(q-1)/(qD)$。最后一个坐标是前 $q-1$ 个涨落取负和，其方差为 $\frac1D((q-1)-(q-1)^2/q)=(q-1)/(qD)$，与所有颜色的对称性一致。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

只比较高斯积分，错误地省掉 $\sqrt{\prod a_i}$ 的分母，会得到比
$$
 \sqrt{\frac{\det H_u^{\mathrm{coord}}}
              {\det H_v^{\mathrm{coord}}}}
   =\left(\frac D E\right)^{(q-2)/2}.
$$
但有限计数向量的多项式系数附带因子 $(\prod a_i)^{-1/2}$。均匀点乘积为 $q^{-q}$，有序点乘积为 $q^{-q}Q^{-(q-2)}$，所以相对熵前因子恰为 $Q^{(q-2)/2}$。乘回它才得到 $(QD/E)^{(q-2)/2}=L_q$。由于 $q\ge3$、$Q>1$，错误比严格偏小，会系统性低估单个有序相相对均匀相的概率。

</div>

## 第二十四章　一维 Potts 环的转移矩阵与精确的颜色对比关联

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$\lambda_0=v+q-1=4$、$\lambda_1=v-1=1$，后一根的重数为二。故

$$
Z_4=4^4+2\cdot1^4=258,\qquad \theta=1/4.
$$

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

对比均值为零，且 $s_f^2=(1^2+(-1)^2+0^2)/3=2/3$。分母为 $1+2/256=129/128$。距离一的归一化分子为

$$
\theta+\theta^3+\theta^4=\tfrac14+\tfrac1{64}+\tfrac1{256}
=\tfrac{69}{256},
$$

距离二为 $2\theta^2+\theta^4=2/16+1/256=33/256$。乘 $s_f^2$ 并除以分母，分别得 $23/129$ 和 $11/129$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

此时 $v=1,\theta=0$。两个不同位置的距离 $r$ 取 $1,\ldots,4$，定理分子全部为零，故同色概率为 $1/q=1/3$。在 $K=0$ 时所有 $3^5$ 个构型权重均为一，逐个位置相互独立且均匀地取三种颜色；任意第一个颜色固定后，另一位置同色的概率就是 $1/3$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

对二色标签 $s_i=\pm1$，同色指标等于 $(1+s_i s_{i+1})/2$，所以 Potts 权重

$$
e^{K\sum_i(1+s_i s_{i+1})/2}
=e^{Kn/2}\exp\left(\frac K2\sum_i s_i s_{i+1}\right).
$$

前一个常数不影响归一概率，因此 Potts 耦合 $K$ 对应 Ising 耦合 $K/2$。二色情形 $s_f^2=1$，$q-2=0$ 且 $\theta=(e^K-1)/(e^K+1)=\tanh(K/2)$，关联公式恰化为 $(\theta^r+\theta^{n-r})/(1+\theta^n)$，与 Ising 环形式一致。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

固定 $K$ 时 $0\le\theta<1$，所以 $\theta^n\to0$ 且 $n\theta^n\to0$。代入平均对比方差的显式公式，得到 $n\operatorname{Var}M_n\to s_f^2(1+\theta)/(1-\theta)$。题设给出 $s_f^2=2/3$、$\theta=1/4$，故极限为

$$
\frac23\cdot\frac{5/4}{3/4}=\frac{10}9.
$$

</div>

## 第二十五章　多色闭环的变色边与稀少事件的倾斜 Poisson 极限

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

$a_w=2^w+2(-1)^w$ 对 $w=0,1,2,3,4$ 分别为 $3,0,6,6,18$。由 $\binom4w(1/2)^w a_w$ 得五个未归一化权重依次为 $3,0,9,3,9/8$，总和为 $129/8$。因此概率依次为

$$
\frac{24}{129},\quad0,\quad\frac{72}{129},
\quad\frac{24}{129},\quad\frac9{129}.
$$

均值是 $(2\cdot72+3\cdot24+4\cdot9)/129=252/129=84/43$。用定理25.2 核对，$p=1/2,\theta=1/4$，故均值为 $2(1-1/64)/(1+2/256)=84/43$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

当 $q=2$，$\rho=-1$，权重 $g(w)=1+(-1)^w=2\mathbf1_{\{w\text{ 偶}\}}$。重新归一后的二项基准正是条件于偶数的分布。由第24章，Potts 耦合为 Ising 耦合的两倍 $K=2K_I$，因此 $z=e^{-K}=e^{-2K_I}$，二项参数是 $z/(1+z)$，与 Ising 畴壁参数相同。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

$q=3,\lambda=2$ 给 $c=3,\rho=-1/2$。极限归一分母为 $D=1+2e^{-3}$，前四个倾斜权重 $g(0),g(1),g(2),g(3)$ 分别为 $3,0,3/2,3/4$。故

$$
\Pr(W_\infty=0)=\frac{3e^{-2}}D,\quad
\Pr(W_\infty=1)=0,\quad
\Pr(W_\infty=2)=\frac{3e^{-2}}D,\quad
\Pr(W_\infty=3)=\frac{e^{-2}}D.
$$

均值 $2(1-e^{-3})/(1+2e^{-3})$，由阶乘矩公式 $j=1$ 得出。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

$q=4,\lambda=3$，故 $c=4$，而 $s_f^2=(1+1)/4=1/2$。距离比例 $s=1/2$，关联极限为

$$
\frac12\frac{2e^{-2}+2e^{-4}}{1+3e^{-4}}
=\frac{e^{-2}+e^{-4}}{1+3e^{-4}}.
$$

全环平均方差极限为

$$
\frac12\frac{2(1-e^{-4})/4+2e^{-4}}{1+3e^{-4}}
=\frac14.
$$

最后一式因分子整理为 $(1+3e^{-4})/4$ 而得到。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

给定 $w$，所有大小为 $w$ 的边子集均匀，包含某指定边的子集比例为 $\binom{n-1}{w-1}/\binom nw=w/n$；包含两条指定不同边的比例为 $\binom{n-2}{w-2}/\binom nw=w(w-1)/(n(n-1))$（当 $w$ 不足时按零）。记变色指标为 $I_i,I_j$，取总期望得到

$$
\mathbb EI_i=\frac{\mathbb EW}n,\quad
\mathbb E[I_iI_j]=\frac{\mathbb E[W(W-1)]}{n(n-1)}.
$$

令 $D=1+(q-1)\theta^n$。代入定理25.2 的两阶矩，

$$
\operatorname{Cov}(I_i,I_j)
=p^2\left[\frac{1+\theta^{n-2}/(q-1)}D
-\frac{(1-\theta^{n-1})^2}{D^2}\right].
$$

这一式显式体现了闭环颜色返回约束带来的非独立性。

</div>

## 第二十六章

[返回第二十六章习题](26_potts_ring_continuum_color_bridge.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** $p_n=(q-1)z_n/[1+(q-1)z_n]=1/2$，$\theta_n=1-qp_n/(q-1)=1/4$。返回概率为 $[1+2(1/4)^4]/3=43/128$。全程同色等同于四步都不变色，未条件化时概率为 $(1-p_n)^4=1/16$；它已经包含在返回事件中，故条件概率为 $(1/16)/(43/128)=8/43$。也等于定理25.1 中 $W=0$ 的概率。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 三个圆周间隔都等于 $1/3$。矩阵 $S(1/3)$ 每个非对角元均为 $(1-e^{-c/3})/3$。三点颜色互不相同有 $3!=6$ 种有序取法，每一种的三条配对边都用非对角元，因此
$$
               \Pr(\text{三色各不相同})
                 =\frac{6[(1-e^{-c/3})/3]^3}{1+2e^{-c}}.
$$
若 $c=0$ 则为零；若 $c\to\infty$，趋于 $6/27=2/9$，即三个独立均匀颜色同时互异的概率。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 给定 $w$，未条件化构造独立抽取有序跳时和长度为 $w$ 的颜色跳链。此后返回事件只依赖颜色链的第零与最后一色，所以对任意时间集合 $E$，有
$$
 \Pr((\tau_1,\ldots,\tau_w)\in E\mid W=w,\text{返回})
                  =\Pr((\tau_1,\ldots,\tau_w)\in E\mid W=w)
$$
只要返回事件在给定 $w$ 下有正概率。二色三跳不能返回，给定返回后的三跳事件为空；三色三跳可沿三个不同颜色形成三角闭步。当 $\lambda=0$ 时三跳基准自身也不发生，这里比较的是次数的可行性及在 $\lambda>0$ 时的条件律。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 若观测点 $i$ 前后的间隔为 $\ell_-,\ell_+$，将对应两因子对该点颜色求和，得到
$$
       \sum_{a_i}S(\ell_-)_{a_{i-1},a_i}S(\ell_+)_{a_i,a_{i+1}}
                            =S(\ell_-+\ell_+)_{a_{i-1},a_{i+1}} .
$$
这正是删除该点后并成的一段，分母不变。最后只留一点时分子是 $S(1)_{a,a}$，其值不依赖颜色 $a$，且分母是所有对角元之和，所以每种颜色概率为 $1/q$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 两条路径按同样顺序过同样的颜色。只有落在至少一对对应跳时之间的时刻，两路径的颜色才可能不同；这些时间区间的总覆盖长度不超过各时刻误差的总和 $w/n$。因此积分差的绝对值不超过 $2\|f\|_\infty w/n$。当 $w=0$ 时，两条常量路径在耦合下完全相同。

</div>

## 第二十七章

[返回第二十七章习题](27_potts_bridge_occupation_spacing_mixtures.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 段数为 $(2,1,1)$，总参数为四。合并颜色二、三后，$L_1\sim\operatorname{Beta}(2,2)$，其密度为 $6u(1-u)$，均值为 $1/2$。由 (27.2)，$r_1=1/2$、$r_2=1/4$，分母 $w+2=5$，所以 $\operatorname{Cov}(L_1,L_2\mid a)=-1/40$。负关联与总占据只能等于一一致。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** 起始色为第一色时，跳链 $1,2,1$ 给段数 $(2,1)$，第一色的占据密度为 $2u$。起始色为第二色时，段数为 $(1,2)$，密度是 $2(1-u)$。给定 $W=2$ 时两起始色仍等概率，因此两密度的平均恰为一，即 $[0,1]$ 上均匀。固定原点颜色的条件不能忽略，否则会少掉一种带相反偏置的情形。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** 二色时 $c=2\lambda$，中心化指标的单点方差为 $1/4$。第二十五章给距离比例 $r=|s-t|$ 的协方差
$$
                  C(r)=\frac{e^{-cr}+e^{-c(1-r)}}{4(1+e^{-c})}.
$$
在正方形积分得 $2\int_0^1(1-r)C(r)\,dr$；因 $C(r)=C(1-r)$，这恰等于 $\int_0^1C(r)\,dr$。若 $\lambda>0$，积分为 $(1-e^{-c})/[2c(1+e^{-c})]=\tanh\lambda/(4\lambda)$。若 $\lambda=0$ 则 $C(r)$ 恒为 $1/4$，同样符合连续延拓。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 两跳返回的颜色路径是 $a,b,a$，$a\ne b$，每个有序颜色对等可能，所以访问对在 $\binom q2$ 个无序对中均匀。固定这两个颜色而不固定起始色时，两种起始选择同样可能。每种给段数 $(2,1)$ 或 $(1,2)$，混合为二维 $\operatorname{Dirichlet}(1,1)$，等价于随意指定一个颜色的比例 $U\sim\operatorname{Unif}[0,1]$，另一比例 $1-U$。其他颜色比例恒零。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 当 $\lambda\downarrow0$，$W=0$ 的概率 $1/\cosh\lambda$ 趋于一，所以 $L$ 依分布趋于 $\tfrac12\delta_0+\tfrac12\delta_1$。当 $\lambda\to\infty$，其均值恒为 $1/2$，(27.5) 方差趋零，故由 Chebyshev 不等式，$L\to1/2$ 依概率。这里先依据有限环极限得到各个有限 $\lambda$ 对应的桥族，再比较该族两端；并未证明有限环模型中任意发散的 $np_n$ 都可直接按这个桥构造作一致近似。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 若除待刷新位外的自旋和是 $T$，把该位取成 $+1,-1$ 时，总和分别变为 $T+1,T-1$。对数权重之差为
$$
 \frac{a_N}{2N}\bigl[(T+1)^2-(T-1)^2\bigr]+2b_N
 =2(a_N T/N+b_N).
$$
因此重取正自旋的条件概率为 $[1+\tanh(a_N T/N+b_N)]/2$。原为负的那些位共有 $N(1-m)/2$ 个，移除待刷新位后 $T=Nm+1$，这给出 $r_+(m)$；原为正的位共有 $N(1+m)/2$ 个，$T=Nm-1$，用重取负值的概率给出 $r_-(m)$。$\pm1/N$ 来自去掉该位，不是在全磁化上随意加的修正。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** 此时 $m=0,b_N=0$，由奇性 $\tanh(-a_N/N)=-\tanh(a_N/N)$，两个速率同为 $N[1+\tanh(a_N/N)]/4$。故
$$
 B_N(0)=0,\qquad D_N(0)=2[1+\tanh(a_N/N)]\to2.
$$
二次变差率趋于二，SDE 的噪声系数取平方根给 $\sqrt2$，不是二。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 在紧 $x$ 区间内 $r_++r_-\sim N/2$，空间跳长还是 $\delta_N=2N^{-3/4}$，换时钟后所得二次变差率为
$$
 N^\zeta\delta_N^2(r_++r_-)\sim2 N^{\zeta-1/2}.
$$
只有 $\zeta=1/2$ 给有限非零极限；更小的 $\zeta$ 给零，更大的给局部发散。这个计算选择当前空间缩放下的时间，不自动给出其他时间或空间缩放的过程极限。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 记 $z=a_Nm+b_N=N^{-1/4}x+N^{-3/4}(\alpha x+\gamma)$。于是 $z-m=N^{-3/4}(\alpha x+\gamma)$，$N^{3/4}z^3\to x^3$，且 $N^{3/4}O(z^5)\to0$。代入得到 $\gamma+\alpha x-x^3/3$。若 $\alpha>0,\gamma=0$，零点为 $0,\pm\sqrt{3\alpha}$；漂移导数在零处为 $\alpha>0$、在两非零根处为 $-2\alpha<0$。这是确定性漂移的局部性质，扩散中的噪声仍会使路径移动。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 用 $(x\pm\delta_N)^2-x^2=\pm2x\delta_N+\delta_N^2$ 乘各自的速率，直接得到 $\mathcal A_N x^2=2xB_N+D_N$。在纯临界极限，$\mathcal A x^2=2-2x^4/3$，当 $|x|<3^{1/4}$ 时为正，当 $|x|>3^{1/4}$ 时为负。纯漂移方程的平方导数只有 $-2x^4/3$，会漏掉噪声在中央提供的正贡献二。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** 记其他位在 Gibbs 律下的边际为 $\nu$，该位的两个条件概率为 $q_+,q_-$。两种状态的平衡概率分别是 $\nu q_+,\nu q_-$，从 $+$ 到 $-$ 的跳率为 $q_-$，反向为 $q_+$；两边的加权率同为 $\nu q_+q_-$。钟速率统一乘二只给两边同乘二，平衡律和详细平衡不变，但时钟会变快。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** $\mathcal A v=v''+Bv'=p^{-1}(p v')'$，所以 $\int u\mathcal A v\,p=\int u(pv')'=-\int u'v'p$，边界项因紧支持而为零。能量只使用 $g'$，故 $g$ 加常数无影响。若用 $\int fg\,p$ 计算，常数的改变为该常数乘 $\int f p=0$，也是零。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** $f p=-Bp=-p'$，全轴积分为零，而 $H(x)=\int_x^\infty(-p'(y))\,dy=p(x)$，故 $g'=1$，$I_f=\int p=1$。直接积分 SDE，得
$$
 \int_0^T f(X_t)\,dt=X_0-X_T+\sqrt2\,W_T.
$$
平衡时两端差项二阶矩有统一界，随机项方差为 $2T$，交叉项至多 $O(\sqrt T)$。所以方差除以 $T$ 趋于二，与 $2I_f$ 相同。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** $y e^{-y^4/12}$ 是奇函数，故从负 $x$ 到无穷远的尾积分与从 $|x|$ 开始的正侧尾积分相等；再除以偶对称的 $p(x)$ 得 $g'$ 为偶。令 $u=y^2/\sqrt{12}$，
$$
 g'(x)=\frac{\sqrt{3\pi}}2\,e^{x^4/12}
       \operatorname{erfc}\!\left(\frac{x^2}{\sqrt{12}}\right),\qquad
 \operatorname{erfc}(s)=\frac2{\sqrt\pi}\int_s^\infty e^{-u^2}\,du .
$$
由正侧积分表示，$g'(x)$ 严格为正；尾部按命题 29.2 有 $O(|x|^{-2})$，在有限区间连续有界，故平方乘 $p$ 的积分有限且严格为正。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 新的过程可写成 $Y_t=X_{2t}$，其平衡边际仍为 $p$，所以静态方差不变。但两时刻协方差变为 $C_f(2t)$，积分为原来的一半 $I_f/2$；相应时间平均方差系数等于 $I_f$，是原来 $2I_f$ 的一半。若走 Poisson 方程，新算子中 $g/2$ 解 $-(2\mathcal A)(g/2)=f$，同样得到 $\langle f,g/2\rangle_p=I_f/2$。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解。** 差分沿 $e_j$ 对模式 $e^{ik\cdot x}$ 乘以 $e^{ik_j}-1$，因此能量二次型的符号为 $\sum_j|e^{ik_j}-1|^2=D(k)$。在允许的频率上恰在 $k=0$ 处为零，这就是所有角度同时加同一个常数的方向。角差向量 $\delta_x-\delta_0$ 与常数正交，它在 $k=0$ 的分量为零，所以只对 $k\ne0$ 模式取逆便能算出角差方差；移掉零模式不会规定两点的角差。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解。** 用几何级数将非零模式的 $2(1-\cos kr)/D(k)$ 写成 $|\sum_{s=0}^{r-1}e^{iks}|^2$。暂把 $k=0$ 补进去，再做周期频率求和，因为 $0\le s,t<r<L$，正交性给
$$
  \frac1L\sum_k\left|\sum_{s=0}^{r-1}e^{iks}\right|^2=r .
$$
补入的 $k=0$ 项为 $r^2/L$，扣掉后乘 $T/J$，得到 $V_L(r)=(T/J)r(1-r/L)$。固定 $r$ 时趋于 $Tr/J$；同时式子在 $r$ 和 $L-r$ 间对称，从两边绕到同一点的描述一致。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解。** 方差写成 $2T\int(1-\cos(k\cdot x))/D_J(k)\,dk/(2\pi)^2$，其中 $D_J(k)=2\sum_{j=1}^2J_j(1-\cos k_j)$。近零处用 $J_1k_1^2+J_2k_2^2$ 替代分母，误差积分有界。令 $y_j=\sqrt{J_j}k_j$，得 Jacobian 因子 $1/\sqrt{J_1J_2}$，相位中的位置变为 $x'_j=x_j/\sqrt{J_j}$，分母变成 $|y|^2$。变换后的低频区域内可再取一个固定小圆盘，环外仍有界。由二维极坐标计算得到 $(2\pi)^{-1}\log|x'|+O(1)$；由于两刚度固定为正，$\log|x'|-\log|x|$ 有界。乘回 $2T/\sqrt{J_1J_2}$ 即得所求系数。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解。** 去掉角向面积常数，积分为 $\int_0^\delta s^{d-3}ds$。$d=1$ 是二次倒数的发散积分，$d=2$ 是对数发散，$d=3$ 有限。于是三维可把 $1/D$ 和 $\cos(k\cdot x)/D$ 各自看成可积函数的积分，后者用 Riemann–Lebesgue 衰减。二维各项在零频分开就不再可积，且固定 $x$ 时余弦在零频附近接近一；必须在同一个分子里用 $1-\cos(k\cdot x)$ 消除奇性。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解。** 式 (30.4) 给 $\log C(r)=-\eta\log r+O(1)$，其中 $\eta=T/(2\pi J)$。相减后
$$
 \log[C(r^2)/C(r)]
   =-\eta(2\log r-\log r)+O(1)=-\eta\log r+O(1).
$$
故极限为 $-T/(2\pi J)$。若只知 $V(x)=O(\log|x|)$，不知道其主项的系数，也不知道在不同距离的归一值是否收敛，就不能确定相减后的极限。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解。** 对度数 $m$，最小能量为 $\pi Jm^2\log(R/a)$。度数 $2$ 给度数 $1$ 的四倍；度数 $-1$ 和 $1$ 的代价相等。常相位的度数零，能量确为零；但例如只随半径平滑转动的相位场度数也为零，径向梯度可以非零，所以实际能量未必为零。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解。** 选 $R_0$ 使以同一中心画的半径 $R_0$ 圆已包住两核，则任何半径 $R>R_0$ 的同心外圆环中，较大圆上的总度数为 $2$。由 (31.1) 圆环能量至少为 $4\pi J\log(R/R_0)$，随 $R\to\infty$ 发散。中性对的大圈总度数为零，(31.2) 的构造还给出远场梯度衰减为距离的平方倒数，因而可有有限全平面能量。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解。** 各在两点周围取半径从 $a$ 到 $d/2$ 的圆环，除可能相接的边界点外互不交。环内每个同心圆的度数依次为 $+1$ 或 $-1$，所以能量合计至少 $2\pi J\log(d/(2a))$。反过来，定理 31.2 构造的中性涡旋对具有这两个度数，其能量为 $2\pi J\log(d/a)+O(J(a/d)^2)$。上下界夹出下确界为 $2\pi J\log(d/a)+O(J)$。这一步不要求 (31.2) 的场就是最小能量解。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解。** 对 (31.2) 直接微分，
$$
 H_{\rm pair}'(d)
  =\frac{2\pi J}{d}+\frac{2\pi J a^2}{d^3(1-a^2/d^2)}
  =\frac{2\pi J d}{d^2-a^2}>0 \quad(d>2a).
$$
所以在这个场族中，分得越开就要付越多核心外能量。导数的首项为 $2\pi J/d$，余项为 $O(Ja^2/d^3)$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解。** 大尺度总权重为 $\int s^{1-b}ds$，带偶极长度平方的为 $\int s^{3-b}ds$。$b=3$ 时前者如 $s^{-2}$ 可积，后者如常数而线性增长；$b=4$ 时前者如 $s^{-3}$ 可积，后者如 $s^{-1}$ 而对数增长。有界的圆核修正不改变这些阶。这只描述孤立对的数目与响应两种不同权重；真实格点模型的多对相互作用和大尺度有效刚度并未进入计算，因此不能从这两条积分直接确定其相变温度。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

由 $(K^{-1})'=-K'/K^2$，得 $x'=-\pi K'=4\pi^4 K^2 y^2$。再用 $\pi K=2-x,\ y=v/(4\pi)$，化为 $x'=(1-x/2)^2v^2$；$v'=xv$ 同时成立。将 $(1-x/2)^2=1-x+x^2/4$ 展开，舍弃的最低总次数项是 $-xv^2$（三次），并非二次的 $v^2$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

取唯一的 $c>0$ 使 $x_0=-m\coth(mc)$，则
$$
 x(\ell)=-m\coth[m(\ell+c)],\qquad
 v(\ell)=\frac{m}{\sinh[m(\ell+c)]}.
$$
它既满足 $x'=x^2-m^2$、$v^2=x^2-m^2$，也匹配初值的正活度。$x+m\sim-2m e^{-2m(\ell+c)}$，$v\sim2m e^{-m(\ell+c)}$。两率之差来自活度的平方才等于 $x^2-m^2$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

对 $x_0=-v_0$，$x=-v_0/(1+v_0\ell)$、$v=v_0/(1+v_0\ell)$，正时间越长越靠近原点。对 $x_0=v_0$，$x=v=v_0/(1-v_0\ell)$，直到离开近临界范围前不断增长。这类最低阶 ODE 的发散时间 $1/v_0$ 不是把稀涡旋近似外推为真实无限活度的依据。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

对称时 $\ell_*=(2/\sqrt\delta)\arctan(b/\sqrt\delta)$，所以 $\ell_*=\pi/\sqrt\delta-2/b+O(\delta)$。若初值为零，只积正半段，得到 $\pi/(2\sqrt\delta)-1/b+O(\delta)$。主系数改变是因为少走了临界瓶颈的负半侧，不是温差发散的幂次变了。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

令 $m=\sqrt{x_0^2-v_0^2}$，有 $x_b>x_0>m$。分离变量得到
$$
 \ell_b=\frac1{2m}
   \left[\log\frac{x-m}{x+m}\right]_{x_0}^{x_b}>0,
$$
在固定 $x_b$ 时有限。这里的 $\delta=-m^2<0$ 与流向低活度固定点的一侧相同，但 $x$ 在正半支、向右增加；当 $x_0<-v_0$ 时它却在负半支，趋近 $-m$ 而到不了正截点。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

令 $z=1-x/2$，则 $dx=-2\,dz$，$2x/F(x)=4(1-z)/z^2$。积分为 $8(1/z+\log z-1)$（减去 $x=0$ 的值）。在零点展开得 $x^2+\frac23x^3+O(x^4)$，故 $x<0$ 时
$$
 v=\sqrt{\Phi(x)}=-x\bigl(1+x/3+O(x^2)\bigr).
$$
相对于直线 $v=-x$，首个相对改动是 $x/3$。绝对改动是 $-x^2/3+O(|x|^3)$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

同样作 $x=\sqrt D\,u$，但现在左端固定为 $-u_0$，右端趋向 $+\infty$。原来的支配界 $C/(1+u^2)$ 不变，故极限为
$$
 \int_{-u_0}^{\infty}\frac{du}{1+u^2}=\frac\pi2+\arctan u_0 .
$$
$u_0=0$ 仅穿过右半，给 $\pi/2$；让 $u_0$ 随后趋向无穷则逼近原定理的 $\pi$。改变的是入口在临界缩放坐标中的位置。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

$\Phi(x_\infty)=x_\infty^2(1+O(x_\infty))=-D$。在负根上得 $x_\infty=-\sqrt{-D}+O(|D|)$，故 $K_R=2/\pi+\sqrt{-D}/\pi+O(|D|)$。在 $D>0$ 时已经穿到正的 $x$ 并离开这段近临界区域，稀涡旋假设此后不再提供同样可靠的预测，不能由此直接算出另一侧的大尺度刚度。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

在负临界分支，$v=\sqrt{\Phi(x)}=-x[1+O(x)]$，故 (33.4) 给 $v(\ell)=\ell^{-1}+O(\log\ell/\ell^2)$。新的 $\ell$ 斜率是 $1/4+(c-1/8)/\ell$ 加可积的项；积分负对数斜率后为
$$
 G(R)\sim A(R/a)^{-1/4}[\log(R/a)]^{1/8-c}.
$$
$O(v)$ 即使趋零，也不一定可积，足以与主 $1/\ell$ 项一起修改对数幂。若只有 $O(v)$ 上界而无首项系数，更无法锁定新的对数幂。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

此时 $\Phi(x)=x^2/f_0+O(|x|^3)$，做同样换元 $x=\sqrt D\,u$ 后，归一化的积分被积函数趋于 $[f_0(1+u^2/f_0)]^{-1}=(f_0+u^2)^{-1}$。初值和截点固定在零点两侧且 $F$ 有正下界，所以仍可用 $C/(1+u^2)$ 支配。积分极限是 $\pi/\sqrt{f_0}$；原定理用 $f_0=1$。这里没有改变幂次 $D^{-1/2}$，只改变时间标度的系数。

</div>
<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**34.1　解。** 由 $\varepsilon u'=(1-u^2)/\sqrt2=\sqrt{2W(u)}$，梯度密度 $\varepsilon u'^2/2=W(u)/\varepsilon$ 与势能密度处处相等。各项可作变量代换，$\int_{\mathbb R} W(u)/\varepsilon\,dx=\int_{-1}^1W(s)/\sqrt{2W(s)}\,ds=\tfrac12\int_{-1}^1\sqrt{2W(s)}ds=\sqrt2/3$。所以每一部分恰为总量的一半，合计 $2\sqrt2/3$，没有残留 $\varepsilon$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**34.2　解。** 等号条件变为 $\varepsilon u'=\sqrt{\alpha}(1-u^2)/\sqrt2$，故 $u(x)=\tanh[\sqrt\alpha(x-x_0)/(\sqrt2\varepsilon)]$。过渡长度尺度由 $\varepsilon$ 变为 $\varepsilon/\sqrt\alpha$，同时界面代价 $\int_{-1}^1\sqrt{2W_\alpha(s)}ds=\sqrt\alpha\,2\sqrt2/3$。势阱越深，壁越窄，却越昂贵，而不是在宽度变小的同时能量也变小。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**34.3　解。** 若正相长度为 $\ell_+$，则 $\ell_+-(6-\ell_+)=2$，所以 $\ell_+=4$、负相长度 $2$。在自由区间可取 $(0,4)$ 为正相、$(4,6)$ 为负相，只有一个界面，极限能量 $\sigma$。圆周上取一个长度 $4$ 的正相弧，剩下负弧长度 $2$，两弧有两个交界，极限为 $2\sigma$。对每个界面使用居中奇对称的过渡形状与拼接，两端纯相台阶的差积分为零，故严格保持平均 $1/3$；这给达到两种极限的恢复序列。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**34.4　解。** 在更大区间 $(-1,L+1)$ 上，令每个 $u_\varepsilon$ 左外侧恒为 $b_0$、右外侧恒为 $b_L$。边界数据相同，故扩展仍在 $H^1$ 内，且新增区域的能量为零。扩展后的 $L^1$ 极限则会在端点迹不匹配时多一个从 $b_0$ 或 $b_L$ 跳到相反值的跃迁。定理 34.2 应用于扩展区域，给下界 $\sigma(\#J_u+\mathbf1_{u(0+)\ne b_0}+\mathbf1_{u(L-)\ne b_L})$。反向恢复时，原来内部的跃迁照旧；在不匹配端点内侧距端点约 $3\varepsilon|\log\varepsilon|$ 处再居中放一条同样的截断过渡，使端点一侧为指定纯相。层距端点趋零而代价为 $\sigma+o(1)$，几何上不改变内侧 $L^1$ 极限。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**34.5　解。** 常数 $m$ 的梯度项为零，$F_\varepsilon(m)=LW(m)/\varepsilon$，其中 $W(m)>0$，故趋正无穷。若另一列有界能量函数在 $L^1$ 中趋于 $m$，定理 34.2 要求极限取值仅为 $\pm1$，矛盾。即使理想两值振荡中的比例给出了平均 $m$，每点有 $|u-m|\ge1-|m|>0$，无法在 $L^1$ 中趋于该常数；弱平均不等于强收敛到材料中间相。

</div>

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1　解。** 此时 $k_n=n$，$b=1$。守恒方程的率为 $n^2(1-n^2/25)$，正增长当且仅当 $0<|n|<5$，即 $\pm1,\pm2,\pm3,\pm4$。连续最优 $k^2=25/2$，而 $3^2=9$ 与 $4^2=16$ 距 $12.5$ 相同，故 $\pm3,\pm4$ 并列最快，率皆为 $144/25$。$n=\pm5$ 中性，$n=0$ 对守恒方程也中性。非守恒 Allen–Cahn 的率 $1-n^2/25$ 在 $n=0$ 最大为一；它允许均匀地离开不稳定平衡，守恒方程却必须在正负空间变形之间补偿总量。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2　解。** 令 $z=m^2$，得到 $\dot z=2z(1-z)$。求解 logistic 方程并取正根，$m(t)=[1+(m(0)^{-2}-1)e^{-2t}]^{-1/2}$。首次达到 $1/\sqrt3$ 对应 $1+(m(0)^{-2}-1)e^{-2t}=3$，故 $t_*=\tfrac12\log[(m(0)^{-2}-1)/2]>0$。每个 Fourier 模幅 $v_n$ 满足 $\dot v_n=[1-3m(t)^2-\varepsilon^2 k_n^2]v_n$；随着 $m(t)$ 变大，系数持续减小，最终趋于 $-2-\varepsilon^2 k_n^2$。均匀轨道自己的移动不能被忽略，初始不稳定系数不是长期固定的指数。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3　解。** 例如取均匀初值 $m(0)=1/2$，Allen–Cahn 给 $\dot m(0)=m(0)(1-m(0)^2)=3/8>0$，此后向 $1$ 演化，总量 $Lm(t)$ 改变。任意有限时 $0<m(t)<1$，$\mu=m^3-m\ne0$，故 $\dot{\mathcal E}=-L(m^3-m)^2<0$。同一初值若用 Cahn–Hilliard，$\mu$ 空间上恒定，所以 $\mu_{xx}=0$、$\mu_x=0$，解保持 $1/2$ 且能量不变。一个模型要化学势本身消掉，另一个只要求它空间上不变即可停止。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4　解。** $B_2^\ast\operatorname{sech}y=3\operatorname{sech}y\tanh y$，平方积分为 $9\int_{-1}^1z^2dz=6$（令 $z=\tanh y$）。归一化函数 $\varphi=\sqrt{3/2}\operatorname{sech}y\tanh y$ 是奇函数，零核 $\operatorname{sech}^2 y$ 为偶，故正交。又 $B_2B_2^\ast\operatorname{sech}y=3\operatorname{sech}y$，作用 $B_2^\ast$ 可知 $B_2^\ast B_2\varphi=3\varphi$，所以 $\mathscr L\varphi=(3/2)\varphi$，恰达到正谱下界。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5　解。** 因 $\mathscr Lq'=0$ 且 $\mathscr L$ 自伴，线性解为 $v(t)=\alpha q'+e^{-t\mathscr L}h$，其中 $\|v(t)-\alpha q'\|_2\le e^{-3t/2}\|h\|_2$。同时 $q(x-d)-q(x)=-d q'(x)+O_{L^2}(d^2)$，余项可用 $\|q''\|_2 d^2/2$ 控制。于是 $\alpha q'$ 对应一阶的界面位移 $d=-\alpha$，并不是一个改变过渡层内部形状的增长模。这个识别只是一阶线性意义上的平移解释，不能据此确定任意大非线性扰动最终选择哪一条平移壁。

</div>

## 第36章　圆周上必须交替出现两种相，从多长开始才真的分相

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

把 $u=\sum_n c_ne^{2\pi inx/L}$ 代入 $u(x+L/2)=-u(x)$，半周移位使第 $n$ 项乘 $(-1)^n$，所以 $((-1)^n+1)c_n=0$，偶数系数全零。Parseval 给 $\int |u'|^2=L\sum_n (2\pi n/L)^2|c_n|^2\ge (2\pi/L)^2\int u^2$。取 $u=\sin(2\pi x/L)$ 达等号，故常数尖锐。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

记 $b=1-(2\pi/L)^2>0$，$z=c^2\ge0$，则能量差为 $-Lb z/4+3Lz^2/32$。这是严格凸二次式，导数 $-Lb/4+3Lz/16$ 为零于 $z=4b/3>0$，最优差为 $-Lb^2/6$。因此试探族相对均匀态的能量下降是 $Lb^2/6$；这仅是试探族结果，不宣称该正弦就是非线性最小点。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

由 $(u''-W'(u))u'=0$，知 $\frac12(u')^2-W(u)$ 为常数。在峰值 $u=a,u'=0$ 得该常数为 $-W(a)$。用双井势展开为 $(u')^2=\frac12[(1-u^2)^2-(1-a^2)^2]=\frac12(a^2-u^2)(2-a^2-u^2)$。过零且向上时 $u'>0$，故 $u'(0)=a\sqrt{1-a^2/2}$。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

设基本周期为 $P$，$u=w$ 周期重复 $m$ 次；记 $U=\int_0^P W(w)dx$、$K=\int_0^P\frac12|w'|^2dx>0$，所以原势能、梯度能分别为 $mU,mK$。取 $v(x)=w(x/m)$，用 $s=x/m$ 换元，势能为 $mU$，导数 $v'=w'(s)/m$，梯度能为 $K/m$，即原来的 $1/m^2$ 倍。$v(x+L/2)=w(x/m+P/2)=-v(x)$，因此在相同可行类中下降，不能是最小点。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

在 (36.6) 用 $(1-z)^{-1/2}=1+z/2+3z^2/8+O(z^3)$，$z=a^2(1+\sin^2\phi)/2$。除以 $2\pi$ 后相当于在 $[0,\pi/2]$ 取归一化平均。$\langle\sin^2\phi\rangle=1/2$、$\langle\sin^4\phi\rangle=3/8$，故二阶系数 $\frac14(1+1/2)=3/8$；四阶系数 $\frac{3}{32}(1+2\cdot1/2+3/8)=57/256$。因为 $z=O(a^2)$ 一致成立，余项为 $O(a^6)$。

</div>

## 第37章　两条反周期相壁之间拉开距离，最小能量为什么趋向两条独立界面的成本

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

沿周期轨道首积分为 $\frac12(u')^2=W(u)-W(a)$，故 $\frac12(u')^2+W(u)=(u')^2+W(a)$。将常数项在长度 $L$ 上积分给 $LW(a)$；梯度平方项利用四个相等的四分之一周期，在上升四分之一内以 $u$ 换元，得到 $4\int_0^a\sqrt{2(W(u)-W(a))}du=H(a)$。因此在非零最小分支 $M(L)=H(a)+LW(a)$，均匀分支精确 $L/4$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

(37.3) 给 $M'=W(a)>0$（$0<a<1$），$M''=W'(a)/P'(a)<0$，因为 $W'(a)=a(a^2-1)$ 严格负而 $P'$ 正。由微积分基本定理，该差商是 $M'$ 在长度区间上的平均；严格单调递减的导数，其平均严格夹在两端的值之间，即所求不等式。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

由第36.2题，节省量为 $Lb^2/6$，$b=1-(2\pi/L)^2$。令 $L=2\pi+\Delta$，则 $b=\Delta/\pi+O(\Delta^2)$，所以 $Lb^2/6=\Delta^2/(3\pi)+O(\Delta^3)$，与 (37.5) 的真实最小节省同领先阶。试探解近临界给对首项，但不保证大长度时形状或能量精确。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

设 $\delta=1-a^2$，由 (37.6) 有 $\log\delta/L\to-1/(2\sqrt2)$。而 $1-a=\delta/(1+a)$，后一因子趋 $1/2$，故 $\log(1-a)/L\to-1/(2\sqrt2)$。又 $W(a)=\delta^2/4$，所以 $\log W(a)/L\to-1/\sqrt2$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

任意 $0<\epsilon<\lambda$，充分大 $s$ 时 $e^{-(\lambda+\epsilon)s}\le G(s)\le e^{-(\lambda-\epsilon)s}$。于是尾积分夹在 $e^{-(\lambda+\epsilon)L}/(\lambda+\epsilon)$ 与 $e^{-(\lambda-\epsilon)L}/(\lambda-\epsilon)$ 之间。取对数除以 $L$ 再令 $\epsilon\downarrow0$ 即得结论。反例取 $G(s)=e^{-\lambda s}(2+\sin s)$，其中正的有界因子保证同样的对数极限，但尾积分为 $e^{-\lambda L}[2/\lambda+(\lambda\sin L+\cos L)/(\lambda^2+1)]$，它与 $G(L)/\lambda$ 的比随 $L$ 周期变化并不趋一，故仅有对数极限不能确定前因子。

</div>


## 第38章　反周期相场的最小构型如何变形，只有整体平移可以不付二阶能量代价

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

由 $W(u)=\frac14-\frac12u^2+\frac14u^4$，逐次展开得到精确多项式
$$
 E_L(u+\varepsilon v)-E_L(u)
 =\varepsilon\int_0^L(u'v'+(u^3-u)v)dx
   +\frac{\varepsilon^2}{2}Q_u(v)
   +\varepsilon^3\int_0^Luv^3dx
   +\frac{\varepsilon^4}{4}\int_0^L v^4dx .
$$
周期分部积分把一次系数变为 $\int_0^L(-u''+u^3-u)v\,dx=0$。该展开在固定周期 $H^1$ 下合法，因为一维 $H^1$ 连续嵌入 $L^\infty$，所有多项式积分都有限。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

由 $b(a)=a\sqrt{1-a^2/2}$，求导为 $\sqrt{1-a^2/2}-a^2/[2\sqrt{1-a^2/2}]=(1-a^2)/\sqrt{1-a^2/2}>0$。$u_a'$ 的初始数据为 $(b(a),u_a''(0))=(b(a),0)$，而 $w_a$ 的初始数据为 $(0,b'(a))$，二者行列式为 $b(a)b'(a)=a(1-a^2)>0$。两个解满足同一实二阶方程 $v''=V_u v$，Wronskian $u_a' w_a'-(u_a')' w_a$ 的导数恒零，因此常数为 $a(1-a^2)$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

对半周期关系求参数导数得
$$
 w_a(x+P(a)/2)+\frac{P'(a)}2 u_a'(x+P(a)/2)=-w_a(x).
$$
空间导数满足 $u_a'(x+P(a)/2)=-u_a'(x)$，故整理为 (38.7)。因为 $P'(a)>0$ 且 $u_a'\not\equiv0$，右边多出非零失配项，$w_a$ 并非固定原长度的反周期函数；不能把它作为允许的振幅零模。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

半周移位不改变 $V_u$、积分和导数平方型。记对应双线性型为 $Q_u(v_+,v_-)$，有
$Q_u(v_+,v_-)=Q_u(Sv_+,Sv_-)=Q_u(v_+,-v_-)=-Q_u(v_+,v_-)$，
故交叉项为零，得二次型分解。对反周期 $v$，令 $v_0=v-\langle v,u'\rangle u'/\|u'\|_2^2$，则 $v_0\perp u'$，且因 $\mathcal H_u u'=0$，有 $Q_u(v)=Q_u(v_0)$。用 (38.8) 得所要求的下界。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

$L=2\pi$ 时反周期只允许奇数 Fourier 编号，Hessian 本征值为 $k^2-1$。去除 $k=\pm1$ 的两个实模态后，最小剩余本征值为 $3^2-1=8$。对 $v=c\sin x$，二次项因 $\int v'^2=\int v^2$ 为零，四次项为 $\frac{c^4}4\int_0^{2\pi}\sin^4x\,dx=3\pi c^4/16$，当 $c\ne0$ 时严格正。故 Hessian 有零本征值不等于这些方向上能量恒定；此处首先出现的是严格正的四次能量代价。

</div>

## 第39章　同一条双壁构型，在允许一般周期扰动时为什么仍可能是鞍点

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

令 $z=f/\theta$，则 $f'=\theta'z+\theta z'$，所以
$$
 f'^2+V_u f^2=\theta^2 z'^2+2\theta\theta'zz'
                           +(\theta'^2+V_u\theta^2)z^2 .
$$
由于 $\theta''=V_u\theta$，后两项恰等于 $(\theta\theta'z^2)'$，在 $f$ 紧支撑时边界值为零，给身份。若端点 $f$ 不为零，由于 $\theta$ 在端点为零，$z=f/\theta$ 会产生奇异性，全导数边界项也未必消失；因此此身份不能直接对所有周期函数使用。推到 Dirichlet 形式域时采用紧支撑函数稠密性，而非任意忽略边界项。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

因为 $Q_u(u')=0$ 且绝对值不改变模方积分，有 $Q_u(f)=0$。由峰谷区间积分与 $\theta''=V_u\theta$，
$$
 Q_u(f,1)=2[\theta'(x_0+L/2)-\theta'(x_0)]=-4a(1-a^2).
$$
取 $a=1/2$，得到 $Q_u(f,1)=-3/2$，于是
$Q_u(f+\varepsilon)=2\varepsilon Q_u(f,1)+\varepsilon^2Q_u(1)
 =-3\varepsilon+\varepsilon^2Q_u(1)$，一次系数为 $-3$。充分小的正 $\varepsilon$ 给严格负值。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

在 $\mathcal P_+$ 上，点值 $v_+(x_0)$ 为连续的线性泛函且在常数函数 $1$ 上取非零值，因此其零空间余维一。在完整空间，映射 $v\mapsto(v+Sv)(x_0)/2$ 同样是非零线性泛函，零空间即定理39.2 用的余维一空间。对任意二维线性子空间 $D$，限制该泛函到 $D$ 后，核维数至少一；取一个非零核向量，由半周期 Dirichlet 非负性和反周期非负性得 $Q_u(v)\ge0$，与 $D$ 上严格负定矛盾。更高维同理，所以负定子空间维数至多一。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

由上一章二阶强制性，$Q_{u_\tau}(w)\ge c_*\|w\|_{H^1}^2$。Taylor 展开及 $|u_\tau|\le1$ 给
$$
 E_L(v)-M(L)=\frac12Q_{u_\tau}(w)+\int u_\tau w^3dx+\frac14\int w^4dx
 \ge\frac{c_*}{2}\|w\|_{H^1}^2-\|w\|_\infty\|w\|_2^2 .
$$
以 $\|w\|_\infty\le c_*/4$ 代入，再用 $\|w\|_2^2\le \|w\|_{H^1}^2$，得到 $E_L(v)-M(L)\ge(c_*/4)\|w\|_{H^1}^2$，即所需下界。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

当 $L=2\pi$、$u=0$，Hessian 为 $-\partial_x^2-1$。完整周期 Fourier 模态 $k\in\mathbb Z$ 的本征值为 $k^2-1$，负值仅 $k=0$（常数模态）一个，零值 $k=\pm1$ 为两个实模态。反周期只允许奇数 $k$，排除了常数方向，故负值零个、零值仍两个。这里 $u'=0$，相位平移不能产生非零核向量，零核是均匀态跨越临界长度时的两条振幅方向；在 $L>2\pi$ 的非零单周期反周期最小点，由定理38.2 唯一零核是非零的平移导数，维数一。

</div>


## 第四十章习题解答

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

由 $F_m'(\theta)=(1-m\sin^2\theta)^{-1/2}$，反函数导数为 $d$，故 $s'=cd$。平方并用 $c^2=1-s^2,d^2=1-ms^2$ 即得所需式。置 $u=as$、$z=kx$，
$$
 (u')^2=k^2(a^2-u^2)(1-mu^2/a^2)
       =\tfrac12(a^2-u^2)(2-a^2-u^2)
       =2(W(u)-W(a)).
$$
第二个等号用了 $k^2=1-a^2/2,mk^2=a^2/2$，末式直接展开 $W$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

用 $s'=cd,d'=-msc$，得到 $(sd)'=c(d^2-ms^2)=c(1-2ms^2)$。继而
$$
 (sd)''=-sd(1-2ms^2)-4ms c^2 d
       =-(1+4m)sd+6ms^3 d.
$$
所以 $\mathcal A_m(sd)=(1+4m)sd$。因 $s(0)=0,c(K)=0$，其值在 $0$ 为零、导数在 $K$ 为零。内部 $s,d>0$，于是它是 DN 基态。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

DD 形式域包含于 ND 形式域，所以 $E_{\mathrm{DD},0}\ge E_0$。若相等，则 DD 极小向量也是 ND 极小向量，必为 $cd$ 的非零倍数。但 $(cd)(0)=1$，不满足 DD 条件；因此严格大于。利用余维一，ND 和 DN 的第二本征值都不小于 $E_{\mathrm{DD},0}$，却没有纯粹凭这两个下界得到它们之间的大小顺序。两个问题的形式域彼此并无包含关系，本章的谱隙结论也不需要该比较。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

$m=(1/2)/(3/2)=1/3$，$k^2=3/4$。两 Lamé 本征值为 $4/3,7/3$，乘以 $k^2$ 再减去一，分别得到 $0,3/4$。零值对应 $cd=s'$，从 (40.3) 知 $u_a'=ak cd$，故它是平移模。$sd$ 为与之正交的最小正模态。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

写 $\lambda_*=3a^2/2$。由 (40.6) 得 $\|v\|_2^2\le Q(v)/\lambda_*$，由势的下界得 $\|v'\|_2^2\le Q(v)+\|v\|_2^2$，相加即
$$
 Q_{u_a}(v)\ge (1+2/\lambda_*)^{-1}\|v\|_{H^1}^2
 =\frac{3a^2}{3a^2+4}\|v\|_{H^1}^2.
$$
这个具体常数不宣称为最优 $H^1$ 常数，但对每个非零振幅均严格正。

</div>

## 第四十一章习题解答

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

由于 $(s^2)''=2-4(1+m)s^2+6ms^4$，展开
$$
 \mathcal A_m(1-As^2)
 =A(2-4(1+m)s^2+6ms^4)+6ms^2(1-As^2)
 =2A+(6m-4(1+m)A)s^2 .
$$
令它等于 $E(1-As^2)$，常数项给 $E=2A$，二次项给 $A^2-2(1+m)A+3m=0$。根为 $1+m\pm\sqrt{1-m+m^2}$。记 $r=\sqrt{1-m+m^2}$；$(1+m)^2-r^2=3m>0$ 给 $r<1+m$，$r^2-m^2=1-m>0$ 给 $r>m$，因此 $0<1+m-r<1$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

$E_+-E_{\mathrm D}=2r-(2-m)$，两被比较量均正，平方差为 $4(1-m+m^2)-(2-m)^2=3m^2>0$，故严格正。当 $m=1/2$ 时 $r=\sqrt3/2,k^2=2/3$，所以
$$
 \lambda_-=1-\frac{2\sqrt3}{3},\qquad
 \lambda_{\mathrm D}=2,\qquad \lambda_*=3mk^2=1.
$$
可核对 $\lambda_-<0<1<2$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

令 $t=1/(\sqrt\delta\,w)$，则 $|dt|=dw/(\sqrt\delta\,w^2)$。分母为
$$
 \sqrt{(1+t^2)(1+\delta t^2)}
 =\frac{\sqrt{(1+\delta w^2)(1+w^2)}}{\sqrt\delta\,w^2}.
$$
两因子相消得到与原积分完全相同的正测度。倒数映射的唯一正不动点解 $t=1/(\sqrt\delta\,t)$，即 $T=\delta^{-1/4}$，两半积分相等。这是加倍积分的原因，不是忽略无穷区间尾项。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

利用 $m=a^2/(2-a^2)$，
$$
 \frac{1-m}{1+m}=1-a^2,\qquad \frac{2r}{1+m}=\sqrt{1+3(1-a^2)^2}.
$$
故
$$
 \lambda_-=1-\sqrt{1+3(1-a^2)^2}
 =-\frac{3(1-a^2)^2}{1+\sqrt{1+3(1-a^2)^2}}.
$$
除以 $W(a)=(1-a^2)^2/4$ 并令 $a\uparrow1$，得比值趋于 $-12/2=-6$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

由定理41.4 证明中的 $\delta\sim16 e^{-L/(2\sqrt2)}$ 和 $1-a^2=\delta/(2-\delta)$，知
$$
 M'(L)=W(a(L))\sim16 e^{-L/\sqrt2}.
$$
由 (37.7)，$2\sigma-M(L)=\int_L^\infty M'(s)ds$。对任给 $\varepsilon>0$，取 $L$ 足够大使所有 $s\ge L$ 上 $M'(s)$ 介于 $(16-\varepsilon)e^{-s/\sqrt2}$ 和 $(16+\varepsilon)e^{-s/\sqrt2}$ 之间，积分并令 $\varepsilon\downarrow0$，得到
$$
 2\sigma-M(L)\sim16\sqrt2\,e^{-L/\sqrt2}.
$$
这里需要的不只是 (37.8) 中的对数尺度，而是有乘法常数的导数等价。

</div>

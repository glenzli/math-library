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

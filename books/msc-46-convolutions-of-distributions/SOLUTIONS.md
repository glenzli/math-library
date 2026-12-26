# 习题解答

## 测试窗口和卷积

<div data-mb-solution="distribution-convolution-delta-derivative-answer" data-mb-for="distribution-convolution-delta-derivative">

**1.1** 固定横坐标，先读 $\delta_b'$，得到 $-\partial_y\psi(x,b)$；再读 $\delta_a$，得到 $-\partial_y\psi(a,b)$。卷积按命题 1.2 的平移公式为
$$
(\delta_a*\delta_b')[\varphi]=\delta_b'[\varphi(\,\cdot+a)]=-\varphi'(a+b)=\delta'_{a+b}[\varphi].
$$
也可用卷积截断直接求导，因为截断在 $(a,b)$ 邻域恒为一，那里不留下截断导数。

</div>

<div data-mb-solution="distribution-convolution-positive-combs-answer" data-mb-for="distribution-convolution-positive-combs">

**1.2** 每个紧支撑测试只含有限项，所以 $T,S$ 在任何固定窗口中有零阶估计。它们都右支撑，加法为真映射。对 $\varphi$，只有有限多组非负整数 $(i,j)$ 满足 $i+j$ 落入测试支撑；在这些点截断等于一。按和收集，得到
$$
(T*S)[\varphi]=\sum_{i,j\ge0}\varphi(i+j)
              =\sum_{n\ge0}(n+1)\varphi(n).
$$
等号右侧的系数是 $i$ 从 $0$ 到 $n$ 的 $n+1$ 个选择，各有唯一 $j=n-i$。

</div>

<div data-mb-solution="distribution-convolution-sparse-proper-answer" data-mb-for="distribution-convolution-sparse-proper">

**1.3** 若 $j\le k+1$，有 $2^j\le 2\cdot2^k$，故 $|2^j-3\cdot2^k|\ge2^k$。若 $j\ge k+2$，则 $2^j\ge4\cdot2^k$，仍有同一下界。对任意紧集 $K\subset[-M,M]$，$2^j-3\cdot2^k\in K$ 只可能发生在 $2^k\le M$ 的有限多个 $k$ 上。固定其中任意 $k$，$2^j\le M+3\cdot2^k$ 又限制了有限多个 $j$。故 $C_K$ 是有限集，尤其紧。这里真映射来自幂之间的间隙，而不需要下有界的共同方向。

</div>

<div data-mb-solution="distribution-convolution-coordinate-factor-answer" data-mb-for="distribution-convolution-coordinate-factor">

**1.4** 乘坐标不增大支撑，因而可以选同一个原来的截断 $\chi$ 计算三边。左边作用在 $\varphi$ 上给出 $(T\otimes S)[\chi(x,y)(x+y)\varphi(x+y)]$。利用分布乘坐标的定义，右端两项的测试分别为 $x\chi(x,y)\varphi(x+y)$ 和 $y\chi(x,y)\varphi(x+y)$。它们加起来恰好等于左端测试；这些测试都是紧支撑，故等式合法。

</div>

<div data-mb-solution="distribution-convolution-opposite-combs-answer" data-mb-for="distribution-convolution-opposite-combs">

**1.5** 对任何固定紧支撑测试，$T_N$ 与 $S_N$ 的和都从某个 $N$ 起不再改变，其极限在每个紧窗口中有零阶估计。取 $\varphi$ 支撑于 $(-1/2,1/2)$ 且 $\varphi(0)=1$。$T_N*S_N$ 对 $\varphi$ 的读数是 $\sum_{0\le i,j\le N}\varphi(i-j)$，只有 $i=j$ 时非零，每项等于一。因此读数是 $N+1$，不收敛。虽然各分布列都逐测试收敛，这里的卷积读数同时收到了更多远距离的抵消配对。

</div>

## 因果响应

<div data-mb-solution="causal-convolution-shifted-impulse-answer" data-mb-for="causal-convolution-shifted-impulse">

**2.1** 定理 2.2 给出唯一的右支撑解 $U=H_a*\delta_c$。命题 1.2 和交换性把它写成 $H_a[x\mapsto\varphi(x+c)]$ 的读数，即普通函数 $1_{(c,\infty)}(x)e^{a(x-c)}$ 的分布。该函数在 $x>c$ 一直为正，$x<c$ 时为零，所以支撑正好是 $[c,\infty)$。

</div>

<div data-mb-solution="causal-convolution-differentiated-impulse-answer" data-mb-for="causal-convolution-differentiated-impulse">

**2.2** 由 $H_a*\delta_0=H_a$，把导数移到该卷积的第二项得 $H_a*\delta'_0=DH_a$。命题 2.1 说明 $DH_a=aH_a+\delta_0$。因此由定理 2.2，所求唯一右支撑解是普通项 $a e^{ax}1_{(0,\infty)}(x)$ 对应的分布加 $\delta_0$。点冲激不能被普通项吸收。

</div>

<div data-mb-solution="causal-convolution-repeated-step-answer" data-mb-for="causal-convolution-repeated-step">

**2.3** 重根的核是 $K_{a,a}(t)=1_{(0,\infty)}(t)t e^{at}$。推论 2.3 给出卷积解。由于输入在正半轴为一，在每个有限窗口可用 Fubini 把它写成 $x>0$ 时的 $\int_0^x t e^{at}\,dt$，$x<0$ 时为零。当 $a=0$，积分是 $x^2/2$。若 $a\ne0$，利用原函数 $e^{at}(at-1)/a^2$ 得
$$
u(x)=1_{(0,\infty)}(x)\frac{e^{ax}(ax-1)+1}{a^2}.
$$
普通函数在单点的取值不改变对应分布；上述表达式两边在 $x=0$ 都可以取零。

</div>

<div data-mb-solution="causal-convolution-advanced-answer" data-mb-for="causal-convolution-advanced">

**2.4** 符号给出
$$
(P_aG_a)[\varphi]
=\int_{-\infty}^0 e^{ax}\big(\varphi'(x)+a\varphi(x)\big)\,dx
=\varphi(0).
$$
$H_a-G_a$ 在两侧都等于 $e^{ax}$，两者在单点可能的差异不影响积分，故差是整个实线上的正则分布 $e^{ax}$。因而不要求右支撑时已经有两个不同的冲激响应。更一般，定理 2.2 证明里的乘积法则与“导数为零则为常数”表明：任一已有解可加任意 $C e^{ax}$，且任何两解的差都只能是这种形式。

</div>

<div data-mb-solution="causal-convolution-discrete-train-answer" data-mb-for="causal-convolution-discrete-train">

**2.5** 在任意有界区间内，所求函数可以写成
$$
u(x)=\sum_{0\le n<x}c_n e^{a(x-n)}.
$$
在 $x\le0$ 时这是空和。对任何固定有限上界，只有有限多个整数 $n$ 可能进入和，所以即使整个系数列无界，该函数仍局部有界可积。对任一紧支撑测试，卷积中只可能使用测试窗的最大点以下的那些冲激（因为 $H_a$ 支撑在 $[0,\infty)$），便可将有限多项逐个应用习题 2.1 的平移公式。故这个函数的分布就是 $H_a*T$，由定理 2.2 得存在唯一。

</div>

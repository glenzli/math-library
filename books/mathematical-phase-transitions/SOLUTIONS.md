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

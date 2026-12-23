# 第十九章　零点在边缘挤成什么样，温度下降又会改变什么

一维环的零点留出一段缺口，但缺口之外并不均匀。离缺口边缘越近，在同样小的一段里反而能遇到更多零点。这种堆积有明确的平方根尺度，可以与无限链压力的复场奇点核对。还要区分两种极限：温度固定时缺口不消失；若链越长、温度也越低，畴壁只剩下有限多个，缺口就会进入完全不同的有限体积尺度。

## 19.1 等间隔的是辅助角，不是零点的角

沿用上一章的 $a,\kappa,t_*$，记 $\nu_N=N^{-1}\sum_{j=1}^N\delta_{t_{j,N}}$ 为虚场角上的零点经验分布。

**命题 19.1（极限零点密度）。** 固定 $0<a<1$，$\nu_N$ 弱收敛到区间 $(t_*,\pi-t_*)$ 上的概率分布，密度为
$$
f_a(t)=\frac{\sin t}{\pi\sqrt{\sin^2t-a^2}} .
\tag{19.1}
$$
区间以外密度为零。在左端 $f_a(t_*+\delta)\sim \pi^{-1}\sqrt{a/(2\kappa)}\,\delta^{-1/2}$，右端对称。

**证明。** 任给连续测试函数 $\varphi$，$\nu_N$ 的积分是把 $\varphi(\arccos(\kappa\cos\theta))$ 在 $\theta\in[0,\pi]$ 作等距中点求和，极限即以 $d\theta/\pi$ 积分。这个变量严格递增地送入 $t\in[t_*,\pi-t_*]$；反解 $\theta=\arccos(\cos t/\kappa)$，在内点求导就是（19.1）。近左端，
$$
\sin(t_*+\delta)=a+\kappa\delta+O(\delta^2),
\qquad
\sin^2(t_*+\delta)-a^2=2a\kappa\delta+O(\delta^2).
$$
代入给出渐近式。右端由 $t\mapsto\pi-t$ 的对称性得到。虽然密度在边缘发散，但 $1/\sqrt{\delta}$ 可积，两个端点都没有原子。

这里的密度是对虚场坐标 $t$ 写的，不是对 $z$ 的辐角写的。因为 $z=e^{-2it}$，换成单位圆上的弧角需要同时作变量替换和乘相应 Jacobian；不要把两个密度混为一个。

## 19.2 压力在复场边缘的平方根

**命题 19.2（零缺口内的压力与边缘尖点）。** 固定 $K>0$，实场压力 $p_K(b)=\lim_{N\to\infty}N^{-1}\log Z_N(b)$ 存在且实解析。沿 $b=it$、$0\le t<t_*$ 的延拓满足
$$
p_K(it)=K+\log\!\left(\cos t+\sqrt{a^2-\sin^2t}\right).
\tag{19.2}
$$
当 $\delta=t_*-t\downarrow0$ 时，
$$
p_K(it)=K+\log\kappa+\sqrt{\frac{2a}{\kappa}}\,\sqrt{\delta}+O(\delta),
\qquad
\frac{d}{dt}p_K(it)\sim-\sqrt{\frac{a}{2\kappa}}\,\delta^{-1/2}.
\tag{19.3}
$$

**证明。** 矩阵 $A(b)$ 的两特征值为 $\cosh b\pm\sqrt{\sinh^2 b+a^2}$。实 $b$ 时两值为正（乘积为 $\kappa^2$，和为正），较大值严格大于较小值。取矩阵幂的迹，除以较大值的 $N$ 次方，第二项指数趋零；因此 $p_K(b)=K+\log(\cosh b+\sqrt{\sinh^2 b+a^2})$。实场的根号内严格为正，所以局部可选解析支，压力实解析。沿所述虚场区间，根号内保持正值，两特征值仍正且大小不同。由从 $b=0$ 延续的平方根和对数，即得（19.2）；也可直接在此区间对正实的迹应用同一个最大值论证。

当 $t=t_*-\delta$，根号内为 $2a\kappa\delta+O(\delta^2)$，而 $\cos t=\kappa+O(\delta)$。展开对数得到（19.3）第一式。导数不能只凭未控制的余项形式就逐项求导；从（19.2）直接算，得到 $-\sin t/\sqrt{a^2-\sin^2t}$，故第二式成立。右侧发散并不代表有实场相变：它出现在距真实外场轴为 $t_*>0$ 的虚场上。

## 19.3 链长和低温一起放大

现在允许 $K=K_N$ 随长度变化，记 $a_N=e^{-2K_N}$，设 $N a_N\to\lambda\in[0,\infty)$。这里的 $\lambda$ 是畴壁权重与长度相乘后的极限，不是上一节的特征值。

**定理 19.3（有限畴壁尺度的配分极限）。** 定义整函数 $\mathcal C(u)=\sum_{j\ge0}u^j/(2j)!$。对复数 $w$，
$$
e^{-K_N N}Z_N(w/N)\ \longrightarrow\ 2\mathcal C(w^2+\lambda^2),
\tag{19.4}
$$
且在每个紧复集上一致。在零场 Gibbs 律下，$N^{-1}\sum_{j=1}^N\sigma_j$ 的矩母函数由此趋于 $\mathcal C(w^2+\lambda^2)/\cosh\lambda$。对固定正整数 $j$，最近边缘一侧的零点还有极限
$$
N\,t_{j,N}\longrightarrow\sqrt{\lambda^2+\bigl((j-\tfrac12)\pi\bigr)^2}.
\tag{19.5}
$$

**证明。** 对有界 $w$，一致地有
$$
A(w/N)=I+\frac1N B(w)+o(N^{-1}),\qquad
B(w)=\begin{pmatrix}w&\lambda\\\lambda&-w\end{pmatrix}.
$$
把 $A(w/N)$ 与 $\exp(B(w)/N)$ 比较：差在该紧集上一致为 $o(N^{-1})$，两者范数均不超过 $1+C/N$。逐个替换 $N$ 个因子，用差的范数和其余 $N-1$ 个因子的乘积作界，得到矩阵幂的一致差至多 $N(1+C/N)^{N-1}o(N^{-1})=o(1)$。后者的 $N$ 次幂恰是 $\exp B(w)$。计算 $B(w)^2=(w^2+\lambda^2)I$，奇次幂的迹为零，故 $\operatorname{tr}\exp B(w)=2\mathcal C(w^2+\lambda^2)$。这证明（19.4），无需为 $\sqrt{w^2+\lambda^2}$ 选复分支。除以相同归一化的 $Z_N(0)$，即得到矩母函数极限，分母的极限 $\cosh\lambda>0$。

对于零点，从（18.4）有
$$
\sin^2 t_{j,N}=a_N^2+(1-a_N^2)\sin^2\theta_{j,N}.
$$
固定 $j$ 时，$t_{j,N}\to0$（由余弦公式），两侧乘 $N^2$ 后，右端趋于 $\lambda^2+((j-\tfrac12)\pi)^2$。取正平方根并用 $t/\sin t\to1$，得（19.5）。此时零点到实场轴是 $1/N$ 量级，与固定 $K$ 下零点到**边缘**的 $1/N^2$ 修正是两件不同的事。

## 习题

[本章习题解答](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 求极限零点分布的累积分布函数。在区间内求第一个四分位角、区间中点 $t=\pi/2$ 的概率密度，并说明中位角为何恰为 $\pi/2$。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 求小角段 $[t_*,t_*+\delta]$ 的极限概率的首项。将其系数和（19.3）中压力的平方根系数比较，明确是质量而不是密度。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 记 $S_N=\sum_{j=1}^N\sigma_j$。用 $Z_N$ 在零场的二阶导数，对固定的 $N,a$ 求 $\operatorname{Var}(S_N/N)$ 的精确公式，并推出 $N a_N\to\lambda$ 时的极限（包括 $\lambda=0$）。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 设 $a_N\to0$，但 $N a_N\to\infty$，记 $t_{*,N}=\arcsin a_N$。对固定 $j$ 求 $N^2a_N(t_{j,N}-t_{*,N})$ 的极限。此时 $t_{j,N}$ 与 $t_{*,N}$ 是否同阶？

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 在零场下直接数含 $2r$ 个畴壁的构型，求当 $N a_N\to\lambda$ 时畴壁数的极限分布。解释为什么不能直接把它当成普通的 Poisson 分布。

</div>

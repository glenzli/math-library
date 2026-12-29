# #h-94cad79e66c886cf 抛物线弧的 Hausdorff 长度

例 #h-32631a7bbb3306e5（抛物线的一段）：求 $F(t)=(t,t^2)$（$0\le t\le1$）的像 $\Gamma$ 的 $\mathcal H^1$。

**解。** 令 $w(t)=\sqrt{1+4t^2}$。若 $u,v\in[x,y]\subset[0,1]$，则
$$
\|F(u)-F(v)\|=|u-v|\sqrt{1+(u+v)^2}.
$$
根号中的因子连同根号一起介于 $w(x)$ 与 $w(y)$ 之间。因此 $F$ 在这段上是 $w(y)$-Lipschitz 的，而图上的逆映射是 $1/w(x)$-Lipschitz 的。对两个方向分别用命题 3.2，再用命题 3.3，得到
$$
w(x)(y-x)\le\mathcal H^1(F([x,y]))\le w(y)(y-x).
$$

取等分点 $t_i=i/n$。引理 3.5 给出总费用的上界 $\sum_{i=1}^n w(t_i)/n$。要取下界，先把每个参数区间的两端各缩进 $\eta$，其中 $0<2\eta<1/n$。缩短后的图段在横坐标上至少相隔 $2\eta$，可以用引理 3.5 的等号。原区间上的逆映射估计在缩短后仍然有效，所以由单调性，
$$
\mathcal H^1(\Gamma)\ge\sum_{i=1}^n w(t_{i-1})(1/n-2\eta).
$$
先令 $\eta\downarrow0$。此时上下界分别是连续函数 $w$ 的左、右端点黎曼和。再令 $n\to\infty$，两个和趋于同一个积分：
$$
\mathcal H^1(\Gamma)=\int_0^1\sqrt{1+4t^2}\,dt
=\frac{\sqrt5}{2}+\frac14\log(2+\sqrt5).
$$
最后一步用到了原函数 $\frac12 t w(t)+\frac14\log(2t+w(t))$，它的导数为 $w(t)$。

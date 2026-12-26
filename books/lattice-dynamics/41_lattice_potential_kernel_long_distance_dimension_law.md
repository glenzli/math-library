# 第四十一章　无限周期格中的两个点越离越远时，为什么二维距离按对数增长而三维以上趋于常数

上一章证明固定整数点差的有限周期电阻在周期趋大后，存在一个对每个维数都有限的势核。现在研究这个势核本身的远距离行为，即先完成无限周期极限，再令点差的长度趋无穷。与第三十九章的平均逆迹不同，逐点公式中的振荡分子消去了原点的积分奇性，但当点差越来越远，这个消去的有效频率范围也越来越小。本章严格给出一维的精确线性式、二维的对数首项和三维以上的有限极限，并解释其中的维数临界机制。

## 41.1　一维：先取固定距离极限

一维周期环的有效电阻已经在第三十八章给出：若 $N>|k|$，点差 $k$ 的电阻为
$$
 R_N(0,k\bmod N)=\frac{|k|(N-|k|)}{N}.
$$
对固定整数 $k$，令 $N\to\infty$，由定理40.2得到
$$
 R_1(k)=|k|.
 \tag{41.1}
$$
所以再令 $|k|\to\infty$，距离线性增加，且没有余项。这与二维及高维的正交多方向路径不同，一维不存在平行方向的分散机制。

## 41.2　二维低频部分化为径向积分

令 $d=2$，$z\in\mathbb Z^2\setminus\{0\}$，$r=|z|$ 为 Euclidean 长度。固定一个常数 $a\in(0,1)$，在频域使用圆盘 $B_a=\{\theta:|\theta|<a\}$；它完全位于频域方形内部。由 (40.2) 的 Taylor 公式，
$$
 \lambda(\theta)=|\theta|^2+O(|\theta|^4) \quad(\theta\to0),
$$
且 $\lambda(\theta)\ge4|\theta|^2/\pi^2$。因此在 $0<|\theta|<a$，
$$
 \left|\frac1{\lambda(\theta)}-\frac1{|\theta|^2}\right|\le C ,
 \tag{41.2}
$$
其中 $C$ 可取与点差 $z$ 无关，因为倒数差的分子为 $O(|\theta|^4)$、分母为不小于常数乘 $|\theta|^4$。位于圆盘外的谱符号有严格正下界（唯一零点是原点），所以由 $0\le1-\cos(\theta\cdot z)\le2$，(40.3) 中圆盘外积分在所有 $z$ 上一致有界，(41.2) 替换分母的积分差也一致有界。因而
$$
 R_2(z)=\frac{2}{(2\pi)^2}
         \int_{B_a}\frac{1-\cos(\theta\cdot z)}
                           {|\theta|^2}\,d\theta+O(1)
       \quad(r\to\infty).
 \tag{41.3}
$$
余项不依赖 $z$ 的方向。圆盘积分可将极坐标的角度原点选为 $z$ 的方向；令 $\theta$ 的半径为 $\rho$、方位角为 $\alpha$，得 $\theta\cdot z=\rho r\cos\alpha$、$d\theta=\rho\,d\rho\,d\alpha$。定义角平均
$$
 J(t)=\frac1{2\pi}\int_0^{2\pi}\cos(t\cos\alpha)\,d\alpha .
 \tag{41.4}
$$
于是把 $\rho$ 替成 $t/r$，
$$
 R_2(z)=\frac1\pi\int_0^{ar}\frac{1-J(t)}t\,dt+O(1).
 \tag{41.5}
$$
在小 $t$ 处，$0\le1-J(t)\le t^2/2$，所以 $\int_0^1(1-J(t))dt/t$ 有限。决定远距离首项的是大 $t$ 上 $\int J(t)dt/t$ 能否保持有界。下一节给出不依赖特殊函数渐近公式的证明。

## 41.3　角振荡平均的衰减估计

**引理 41.1（角平均的平方根衰减）。** 存在绝对常数 $C$，使对 $t\ge1$，
$$
 |J(t)|\le C t^{-1/2}.
 \tag{41.6}
$$

**证明。** 考察复振荡积分
$I(t)=\int_0^{2\pi}e^{it\cos\alpha}d\alpha$，
其归一化实部便是 $J(t)$。令 $\delta=t^{-1/2}\le1$，把角区间分为距离 $0,\pi,2\pi$ 不超过 $\delta$ 的邻域，及两个剩余区间 $[\delta,\pi-\delta]$、$[\pi+\delta,2\pi-\delta]$。邻域总长度至多 $4\delta$，由于被积函数绝对值一，其积分绝对值至多 $4\delta$。

对于余下第一段，使用
$(e^{it\cos\alpha})'=-it\sin\alpha\ e^{it\cos\alpha}$，
在端点 $\delta,\pi-\delta$ 上 $\sin\alpha$ 正且至少 $\sin\delta$。分部积分给
$$
 \begin{aligned}
 \int_\delta^{\pi-\delta}e^{it\cos\alpha}d\alpha
 &=\left[\frac{e^{it\cos\alpha}}{-it\sin\alpha}
             \right]_{\delta}^{\pi-\delta}\\
 &\quad-\int_\delta^{\pi-\delta}e^{it\cos\alpha}
                   \left(\frac1{-it\sin\alpha}\right)'d\alpha .
 \end{aligned}
$$
端点项绝对值至多 $2/(t\sin\delta)$。又 $\csc\alpha$ 在 $[\delta,\pi/2]$ 单调递减、在 $[\pi/2,\pi-\delta]$ 单调递增，因此其绝对导数积分恰等于 $2(1/\sin\delta-1)\le2/\sin\delta$，第二项至多 $2/(t\sin\delta)$。该段总绝对值不超过 $4/(t\sin\delta)$。第二区间用同样论证（也可作平移 $\alpha\mapsto\alpha-\pi$，得到共轭积分），给同一界。

最后 $\delta\le1<\pi/2$，故正弦弦界给 $\sin\delta\ge2\delta/\pi$。合并得到 $|I(t)|\le4\delta+8/(t\sin\delta)\le(4+4\pi)t^{-1/2}$。除以 $2\pi$ 并取实部，得到 (41.6)。证毕。

该衰减表明，虽有少数角方向相位导数为零，仍可把这些方向限制在长度随 $t$ 缩小的邻域中；其余方向上分部积分给可控的抵消。更精细的特殊函数展开可以给振荡相位和下一阶项，但本结论已足以确定势核的首项。

## 41.4　二维的准确对数首项

**定理 41.2（二维大点差的对数律）。** 当 $z\in\mathbb Z^2$、$|z|\to\infty$，
$$
 R_2(z)=\frac1\pi\log|z|+O(1).
 \tag{41.7}
$$
其中余项在所有点差方向上统一有界。等价地，势核 $A_2$ 的对数系数为 $1/(2\pi)$。

**证明。** 对充分大的 $r$，$ar>1$，将 (41.5) 的积分分成
$$
 \int_0^{ar}\frac{1-J(t)}t\,dt
 =\int_0^1\frac{1-J(t)}t\,dt+
                    \log(ar)-\int_1^{ar}\frac{J(t)}t\,dt .
$$
第一项为固定有限值。由引理41.1，$\int_1^\infty |J(t)|dt/t\le C\int_1^\infty t^{-3/2}dt<\infty$，故第三项在 $r$ 上一致有界。$\log(ar)=\log r+\log a$，代回 (41.5) 得 (41.7)。系数来自圆周角度积分中的 $2\pi$、原电阻公式的因子二与频率测度的 $(2\pi)^{-2}$，这三者缺一不可。$A_2=R_2/2$，得后者的系数。证毕。

因此二维转角方向虽可能改变有限的余项，却不改变对数增长的首项。这个结果只断言统一有界余项，并未求出方向依赖的精细常数或更高阶修正。

## 41.5　三维以上的有限平台

设 $d\ge3$。由 (40.2) 的小频率下界，原点附近 $\lambda(\theta)^{-1}$ 被常数乘 $|\theta|^{-2}$ 控制。而
$$
 \int_{|\theta|<a}|\theta|^{-2}\,d\theta
       =|S^{d-1}|\int_0^a \rho^{d-3}d\rho<\infty .
$$
频域其他部分连续有界，所以
$$
 G_d^\infty=\int_{[-\pi,\pi]^d}
                  \frac1{\lambda(\theta)}\,d\vartheta(\theta)
                        \in(0,\infty).
 \tag{41.8}
$$
第三十九章已经证明周期格归一化逆迹趋于此常数。下面证明逐点远距离的极限恰是其两倍。

**定理 41.3（三维以上的大点差极限）。** 对 $d\ge3$，
$$
 R_d(z)\longrightarrow 2G_d^\infty
              \qquad (z\in\mathbb Z^d,\ |z|\to\infty).
 \tag{41.9}
$$

**证明。** 由 (40.3)，
$$
 R_d(z)=2G_d^\infty
      -2\int_{[-\pi,\pi]^d}
               \frac{\cos(\theta\cdot z)}{\lambda(\theta)}
                       \,d\vartheta(\theta).
$$
下面直接证明后项趋零。任给 $\epsilon>0$，选充分小 $a>0$，使 $\int_{|\theta|\le2a} \lambda(\theta)^{-1}d\vartheta<\epsilon$（由刚才的可积性）。在频率环面上取光滑函数 $\chi$，它在 $|\theta|\le a$ 为零，在 $|\theta|\ge2a$ 为一，并满足 $0\le\chi\le1$。例如取一个平滑径向截断于原点小球，延拓为外部常值一即可。频域边界附近它恒一，因此周期延拓光滑。

将余弦系数分为 $(1-\chi)/\lambda$ 和 $\chi/\lambda$ 两部分。第一部分的绝对积分至多 $\epsilon$。第二部分对应光滑周期函数 $h=\chi/\lambda$（在原点周围定义为零）。选 $j$ 使 $|z_j|\ge |z|/\sqrt d$，由于 $z_j$ 为非零整数，对 $\theta_j$ 作分部积分，周期边界的两项恰抵消。因此其复 Fourier 系数满足
$$
 \left|\int h(\theta)e^{i\theta\cdot z}\,d\vartheta\right|
 \le |z_j|^{-1}\int|\partial_j h(\theta)|d\vartheta
 \le\frac{\sqrt d}{|z|}
           \max_j\int|\partial_jh|\,d\vartheta \longrightarrow0 .
$$
取实部给余弦系数同样界。固定 $\epsilon$ 先让 $|z|\to\infty$，再令 $\epsilon\downarrow0$，证明后项趋零。证毕。

这里积分绝对可积使得长距离振荡部分直接消失，故得到有限平台；在二维不能使用相同论证，因为分离出来的 $\lambda^{-1}$ 本身在原点具有对数发散，必须始终保留 $1-\cos(\theta\cdot z)$ 的消去组合。三种维数的结论可并列写为
$$
 R_d(z)=
 \begin{cases}
 |z|,&d=1,\\
 \pi^{-1}\log|z|+O(1),&d=2,\\
 2G_d^\infty+o(1),&d\ge3.
 \end{cases}
$$
这些结论的顺序是先固定点差取有限周期极限，再取大点差；若让 $N$ 和点差共同增长，则需证明相应的统一近似，不能仅由上述逐次极限断言同时极限。

## 习题

<div data-mb-exercise="ch41-ex01">

**41.1　一维远距离的精确式。** 利用有限环面电阻公式，计算点差 $k=-7$ 的无限周期距离，比较长度 $N=20$ 的环面值与极限。

</div>

<div data-mb-exercise="ch41-ex02">

**41.2　角平均的低频估计。** 由 $\frac1{2\pi}\int_0^{2\pi}\cos^2\alpha\,d\alpha=1/2$，证明 $0\le1-J(t)\le t^2/4$ 并计算 $\int_0^1[1-J(t)]dt/t$ 的一个数值上界。

</div>

<div data-mb-exercise="ch41-ex03">

**41.3　衰减余项的可积性。** 若已知 $|J(t)|\le C t^{-1/2}$，证明 $\big|\int_M^\infty J(t)dt/t\big|\le2C/\sqrt M$（$M\ge1$），解释它为何不会给二维对数首项增加新的发散项。

</div>

<div data-mb-exercise="ch41-ex04">

**41.4　二维首项比值。** 对 $z_n=(n,n)$，利用 (41.7) 求 $\lim_{n\to\infty}R_2(z_n)/\log n$。若改用势核 $A_2$，这个比值如何变化？

</div>

<div data-mb-exercise="ch41-ex05">

**41.5　高维平台的一项下界。** 对 $d\ge3$，使用 $\int\lambda(\theta)d\vartheta=2d$ 和 Cauchy–Schwarz 证明 $2G_d^\infty\ge1/d$。将其与单位格点距离 (40.7) 比较。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)

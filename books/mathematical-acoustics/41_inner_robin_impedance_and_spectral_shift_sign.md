# 第四十一章　把小孔从声软换成刚性，为什么同一个频率可能改往下走

上章的孔壁把声压压成零，所有局部谱移都向上。但孔壁也可以近似刚性，要求法向导数为零，而不是要求压力为零。两种条件选的是径向函数不同的组合，因此有些模态的位移会直接翻号。把这两类边界放到同一个实 Robin 参数里，还会出现一个更细的现象：恰当选孔壁参数，可以让一个角向次数的首项消失，却不要求整个频率完全不变。

## 41.1　内壁的外法向朝向圆心

仍用第 40 章的圆环，外壁为 Dirichlet，内壁改取
$$
              \partial_n u+\frac{\eta}{\epsilon R}u=0,
                \qquad \eta\ge0 .
\tag{41.1}
$$
$\eta$ 是无量纲的数学边界参数；它不在本章被解释为任意实际衬里的宽频阻抗。圆环在内壁的外法向为 $-\partial_r$，所以 (41.1) 对径向幅度 $f$ 要求 $(\epsilon R) f'(\epsilon R)=\eta f(\epsilon R)$。若漏掉这个法向方向，下面的抵消位置就会算反。令 $z=R\sqrt\lambda$、$s=\epsilon z$，外壁根方程仍形如第 40 章，
$$
    J_m(z)-d_{m,\eta}(s)Y_m(z)=0,\qquad
    d_{m,\eta}(s)=
       \frac{sJ_m'(s)-\eta J_m(s)}{sY_m'(s)-\eta Y_m(s)} .
\tag{41.2}
$$
$\eta=0$ 是内壁刚性；对固定 $\epsilon$ 令 $\eta$ 趋无穷，即得到内壁声软的系数 $J_m(s)/Y_m(s)$。后面的渐近是让孔缩小，不能把这个固定孔的极限顺序偷偷换掉。

## 41.2　角向模的谱移可以有三种领先行为

对固定 $m\ge1$，小参数时 $sJ_m'(s)\sim mJ_m(s)$、$sY_m'(s)\sim-mY_m(s)$。若 $\eta\ne m$ 为固定参数，代入 (40.2) 得
$$
 d_{m,\eta}(s)\sim\frac{m-\eta}{m+\eta}\,
       \frac{\pi(s/2)^{2m}}{m!(m-1)!}.
$$
用第 40 章的简单根展开 (40.5)，得
$$
 \frac{\lambda_\epsilon-\lambda_0}{\epsilon^{2m}}
     \longrightarrow
    \frac{4(j/2)^{2m}}{R^2J_m'(j)^2m!(m-1)!}\,
                           \frac{\eta-m}{\eta+m}.
\tag{41.3}
$$
因此 $\eta<m$ 时频率向下，$\eta>m$ 时向上。对于刚性孔，最低的非轴对称角向模已经给出一个反例，说明「在声腔里放入障碍」不总是使音高增加。这里是固定分支的本征值比较，角向正弦与余弦仍不分开。

在 $\eta=m$，不能把为零的首项当作等价式。用 [Bessel 递推式](https://dlmf.nist.gov/10.6) 的精确形式 $sJ_m'-mJ_m=-sJ_{m+1}$、$sY_m'-mY_m=-sY_{m+1}$，得 $d_{m,m}=J_{m+1}/Y_{m+1}$。故 $z$ 仍在 $J_m$ 的老零点附近，只有内壁带来的系数改用高一阶 Bessel 函数。由 (40.2) 与 (40.5)，
$$
          \lambda_\epsilon-\lambda_0\sim
           \frac{4(j/2)^{2m+2}}{R^2J_m'(j)^2(m+1)!\,m!}\,
                       \epsilon^{2m+2} \qquad(\eta=m).
\tag{41.4}
$$
抵消的是 $\epsilon^{2m}$ 阶，而非全部谱移。这三个结论都能用同一个局部根论证：小 $s$ 时 (41.2) 的分母非零，且 $d_{m,\eta}(\epsilon z)$ 及其 $z$ 导数在 $j$ 的邻域一致趋零（导数也可用习题 41.1 的恒等式）。因此中值定理里的斜率仍趋于原来的 $J_m'(j)$。

## 41.3　轴对称模不只是把上式设成 m 等于零

**命题 41.1（轴对称 Robin 孔的尺度交接）。** 令 $m=0$、$j=j_{0,n}$ 固定。允许 $\eta=\eta(\epsilon)\ge0$ 随孔改变（每个 $\epsilon$ 下仍有限）。则
$$
       \lambda_\epsilon-\lambda_0\sim
       \frac{2}{R^2J_0'(j)^2}\,
            \frac{\eta+j^2\epsilon^2/2}{1+\eta\,|\log\epsilon|}.
\tag{41.5}
$$
在刚性情况下 $\eta=0$，这给正的面积阶位移；在固定正 $\eta$ 时，回到声软孔的对数首项。也就是说，轴对称模与 $m\ge1$ 几种情况的符号并不能通过同一个幂律把 $m$ 连续代回零。

**证明。** 令 $L_s=-\log(s/2)-\gamma_{\rm E}$，$\gamma_{\rm E}$ 为 Euler 常数。小 $s$ 下，$J_0=1+O(s^2)$、$sJ'_0=-s^2/2+O(s^4)$。由第二支解的标准展开，
$$
 Y_0(s)=-\tfrac2\pi L_s+O(s^2(1+L_s)),\qquad
 sY'_0(s)=\tfrac2\pi+O(s^2(1+L_s)).
$$
因为 $\eta\ge0$，分子两个领先项同号，分母两个领先项也同号，因此不会有未控制的相消，且
$$
       d_{0,\eta}(s)=-\frac{\pi}{2}\,
              \frac{\eta+s^2/2}{1+\eta L_s}(1+o(1)).
$$
该误差可对 $\eta\ge0$ 一致取小：分子相对误差为 $O(s^2)$，分母相对误差为 $O(s^2(1+L_s))$。在 $z$ 近 $j$ 的固定区间，$s=\epsilon z$、$L_s=|\log\epsilon|+O(1)$，把分母的 $L_s$ 换成 $|\log\epsilon|$ 也是一致的小相对改动。由习题 41.1，$\partial_z d_{0,\eta}(\epsilon z)$ 至多为 $O(\epsilon^2+|\log\epsilon|^{-2})$，故根展开 (40.5) 仍成立。将该比值与 Wronskian (40.4) 代入即得 (41.5)。$\square$

例如让 $\eta|\log\epsilon|\to L\in(0,\infty)$，(41.5) 的领先项是声软容量首项的 $L/(1+L)$ 倍。这既不同于将孔壁一直设为刚性，也不同于先把每个孔都当成完全声软。分析缩孔时，必须同时说清几何变化和边界参数怎样随它缩放。

## 习题

<div data-mb-exercise="ch41-ex01">

**41.1　导数的分母为什么不会掉进去一个一阶奇点。** 记 $U=sJ_m'-\eta J_m$、$V=sY_m'-\eta Y_m$。用 Bessel 方程证明
$$
    UV'-U'V=(\eta^2+s^2-m^2)\frac{2}{\pi s},
$$
并据此给 $\frac{d}{dz}d_{0,\eta}(\epsilon z)$ 在 $z$ 近固定正数时的一致估计。

</div>

<div data-mb-exercise="ch41-ex02">

**41.2　刚性孔的两个低阶模可以反向移动。** 对 $\eta=0$，分别给 $m=0$ 和 $m=1$ 的谱移首项，比较与声软孔的量级和符号。

</div>

<div data-mb-exercise="ch41-ex03">

**41.3　只抵消二阶，还剩什么。** 对 $m=1$，选择让 $\epsilon^2$ 首项消失的 $\eta$，求下一项的阶数与系数。说明是否真的与无孔时完全同频。

</div>

<div data-mb-exercise="ch41-ex04">

**41.4　两种让 Robin 参数趋零的方法。** 对轴对称模分别取 $\eta=L/|\log\epsilon|$ 与 $\eta=C\epsilon^2$，固定 $L,C>0$。给两种谱移首项，解释为什么「$\eta\to0$」本身还不足以判断它是哪一阶。

</div>

<div data-mb-exercise="ch41-ex05">

**41.5　固定孔径，边界系数能让谱值降下来吗。** 对固定 $\epsilon>0$、固定角向次数，用含内壁 Robin 边界项的变分原理证明：随非负 $\eta$ 增长，本征值不下降。说明这与 (41.3) 的负谱移为何不矛盾。

</div>

[查看习题解答](SOLUTIONS.md#第四十一章)

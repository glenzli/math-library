# 第三十一章　让每一页都量面积，再把接触形式接到书脊上

把带边界的曲面沿圆周排开，绕一圈后用一个回位映射粘合。这样的映射环面还有边界，因而[第八章](08_exact_reeb_return_maps_and_suspensions.md)的接触悬挂并没有自动构造闭三维流形。开书还要求沿每个边界圆接上一个实心环面。这里从任意在边界领圈恒等的保定向回位出发，先在映射环面内做出接触形式，再用能穿过圆盘中心的光滑模型把它接到书脊上。

## 31.1 页的面积形式与边界朝向

设 $\Sigma$ 是紧连通定向曲面，边界非空，$\varphi:\Sigma\to\Sigma$ 保定向且在每个边界领圈逐点恒等。令 $t$ 的周期为 $2\pi$，取
$$
N_\varphi=(\Sigma\times[0,2\pi])/((x,2\pi)\sim(\varphi(x),0)).
$$
在各边界分支，令 $\vartheta$ 为边界正向的角，周期 $2\pi$，$s\ge0$ 为向页内增加的领圈距离参数；页取向由 $d\vartheta\wedge ds$ 给出。在边界环面 $s=0$ 接上 $(\mathbb R/2\pi\mathbb Z)_\vartheta\times D^2$，圆盘极角取 $t$、半径取 $r\le1$，并在接缝上令 $s=r-1$ 延续到 $r\ge1$。于是固定 $t$ 的页沿半径伸至圆盘中心，所有页在中心圆 $r=0$（书脊）相接。在这些坐标中，$d\vartheta$ 是书脊方向，$dt$ 却不能穿过圆盘中心成为光滑一形式。

**引理 31.1（给曲面页固定领圈上的原始形式）。** 可在 $\Sigma$ 上取光滑一形式 $\beta$，使 $d\beta$ 对页取向为正，并在每个边界领圈靠边处满足
$$
\beta=e^{-s}d\vartheta .
\tag{31.1}
$$

**证明。** 先取一形式 $\beta_0$，在窄领圈上等于 (31.1)，用截断把它延拓到页内。若边界有 $b$ 个分支，Stokes 给 $\int_\Sigma d\beta_0=2\pi b$。领圈内 $d(e^{-s}d\vartheta)=e^{-s}d\vartheta\wedge ds$ 为正。可以取一个全局正面积形式 $\Omega$，使它在较窄领圈等于这个导数，且总面积为 $2\pi b$：领圈缩细后其面积任意小，先在其余部分选足够小的正密度并光滑接上，再加一个内支的非负密度调到所需总面积。于是 $\Omega-d\beta_0$ 支撑在内部，且积分为零。使用连通定向曲面内部的最高次紧支 de Rham 定理（积分给 $H^2_c(\Sigma^\circ)\cong\mathbb R$），它等于 $d\eta$，其中 $\eta$ 支撑在内部紧集。取 $\beta=\beta_0+\eta$ 即可。这里的总面积不是任意另选的数；在固定边界原始形式后由 Stokes 决定。

## 31.2 先在映射环面内制造接触性

取光滑 $\chi:[0,2\pi]\to[0,1]$，靠近两端分别恒为 $0,1$，令
$$
\beta_t=(1-\chi(t))\beta+\chi(t)\varphi^*\beta,\qquad
\alpha_N=K\,dt+\beta_t .
\tag{31.2}
$$
因为端面关系是 $(x,2\pi)\sim(\varphi(x),0)$，在末端要用 $\varphi^*\beta$，而不是 $(\varphi^{-1})^*\beta$。两端在小时间带内恒定，所以形式连同所有导数平滑下降。页内微分 $d_\Sigma\beta_t$ 是两个正面积形式的凸组合，处处为正；边界领圈里因 $\varphi$ 恒等，$\beta_t$ 永远等于 (31.1)。

**命题 31.2（足够大的底圆系数）。** 对 $K>0$ 取足够大，(31.2) 在 $N_\varphi$ 上是接触形式，其 Reeb 场正向横过每一页。

**证明。** 逐项展开，
$$
d\alpha_N=d_\Sigma\beta_t+dt\wedge\dot\beta_t,\qquad
\alpha_N\wedge d\alpha_N
=dt\wedge(Kd_\Sigma\beta_t-\beta_t\wedge\dot\beta_t).
\tag{31.3}
$$
页是二维的，页内没有三形式；因 $d_\Sigma\beta_t$ 正，$\beta_t\wedge\dot\beta_t$ 与它的比值是有统一上界的光滑函数，故可使括号内的面积正。对横截性，可直接求 Reeb 场。令页内向量 $Y_t$ 由 $\iota_{Y_t}d_\Sigma\beta_t=-\dot\beta_t$ 唯一确定；与 $Y_t$ 自身配对给 $\dot\beta_t(Y_t)=0$，所以 $\partial_t+Y_t$ 在 $d\alpha_N$ 的核里。在页上，$\beta_t\wedge\iota_{Y_t}d_\Sigma\beta_t=\beta_t(Y_t)d_\Sigma\beta_t$，故 (31.3) 的正性正是 $K+\beta_t(Y_t)>0$。因此
$$
R_N=\frac{\partial_t+Y_t}{K+\beta_t(Y_t)} ,
\tag{31.4}
$$
$dt(R_N)>0$，方向正确。注意并未要求 $\varphi$ 本来就保持 $d\beta$，因为页内的面积形式可随 $t$ 改变；这与第八章的固定辛形式精确悬挂是不同的假设。

## 31.3 加上书脊而不产生极坐标奇点

**定理 31.3（支持这个开书的闭接触形式）。** 可给每个添入的实心环面配接触形式，使其与 (31.2) 光滑粘合，且始终满足：在书脊方向上取正值，$d\alpha$ 在每页的内部是正面积形式，Reeb 场沿书脊正向运动并正向横过其余各页。

**证明。** 在 $0<r\le1$ 写
$$
\alpha_B=f(r)d\vartheta+g(r)dt .
$$
取 $f>0$ 且 $f'<0$（$r>0$），在 $r=1$ 附近令 $f=e^{-(r-1)}$；取 $g>0$（$r>0$）且 $g'\ge0$，在 $r=1$ 附近令 $g=K$。在原点附近取
$$
f(r)=f_0-Ar^2,\qquad g(r)=Br^2,\qquad A,B,f_0>0.
\tag{31.5}
$$
这些条件可同时满足：为 $-f'$ 选正函数，近零等于 $2Ar$，近一等于 $e^{-(r-1)}$，从 $f(1)=1$ 向内积分；为 $g'$ 选非负函数，近零等于 $2Br$，近一为零，通过内支正函数调整其积分为 $K$（先把近零部分缩到足够小的半径）。所以 $A,B$ 可分别指定为任意正数。实际的 $f_0$ 由 $f(1)$ 和积分决定。

在 $r>0$ 时，直接计算
$$
\alpha_B\wedge d\alpha_B=(fg'-gf')\,dt\wedge d\vartheta\wedge dr.
\tag{31.6}
$$
因为 $f>0,g>0,f'<0,g'\ge0$，系数为正。沿页的二形式为 $f'\,dr\wedge d\vartheta$，在取向 $d\vartheta\wedge dr$ 上也为正。在原点用圆盘直角坐标 $(x,y)$，$r^2dt=x\,dy-y\,dx$，故 $\alpha_B=(f_0-Ar^2)d\vartheta+B(x\,dy-y\,dx)$ 光滑，其接触体积在书脊是 $2f_0B\,d\vartheta\wedge dx\wedge dy$，非零且符号与外面一致。书脊上的 Reeb 场是 $f_0^{-1}\partial_\vartheta$；在 $r>0$ 解两条 Reeb 方程得到
$$
R_B=\frac{g'\partial_\vartheta-f'\partial_t}{fg'-gf'} .
\tag{31.7}
$$
因此远离书脊时 $dt(R_B)>0$；到接缝上 $g'=0$、$g=K$，$R_B=K^{-1}\partial_t$，与 (31.4) 一致。两张接缝领圈的形式本身同为 $e^{-(r-1)}d\vartheta+Kdt$，所以不是仅数值相等，而是在重叠开邻域上精确相同。

这种形式称为由该开书**支持**的接触形式。本章证明的是从给定开书造出这样的形式，不使用、也不推出任意接触结构的开书存在定理或唯一对应定理。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 明确检查 (31.2) 的时间接缝。证明若将 $d_\Sigma\beta_t$ 改取两个正面积形式的任意光滑凸组合，它仍为正；说明这不需要回位映射保持原来的面积形式。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 在一个页坐标片中取 $\beta_t=(x+\epsilon\chi(t))dy$、$\alpha_N=Kdt+\beta_t$（仅作局部计算）。直接用收缩方程求 $Y_t,R_N$，并说明 $x$ 方向为何会漂移，尽管每一页上的 $d_\Sigma\beta_t$ 都等于 $dx\wedge dy$。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 在书脊邻域取 $\alpha_B=(3-2r^2)d\vartheta+5r^2dt$。分别计算极坐标中 $r>0$ 的接触系数、书脊处的接触体积与 Reeb 场；说明 (31.7) 中哪些组合有光滑极限。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 在 $S^3=\{|z|^2+|w|^2=1\}$ 上令书脊为 $w=0$，页角为 $\arg w$，取 $\alpha=|z|^2d\arg z+|w|^2d\arg w$（各项在相应坐标为零处按直角式延拓）。检查这形式支持该圆盘开书，算书脊的最小正周期。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 为什么不能把 $Kdt+f(r)d\vartheta$（$K>0$ 常数）直接延到书脊？用一个固定 $\vartheta$、沿半径 $r$ 的圆周上的积分和光滑形式的估计来证明。

</div>

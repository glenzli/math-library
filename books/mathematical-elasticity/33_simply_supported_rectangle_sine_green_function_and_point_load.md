# 第三十三章　给简支矩形板一个点载荷，为什么挠度有限而曲率无界

梁在一点受力时，挠度曲线可以分段写出；二维薄板同样能承受理想化的点载荷，但得先说明“在一点取值”为什么有有限的能量代价。对于四边简支的矩形，正弦模态给每个方向一条可核对的路。本章先证明板的模态刚度是 Laplace 本征值的平方，再用它构造点载荷 Green 函数，分清挠度、斜率与曲率在载荷点表现有何不同。

## 33.1　直边正弦模态同时满足两条简支条件

沿用[上一章](32_kirchhoff_love_plate_energy_and_natural_boundaries.md)的弯曲刚度 $D$、泊松比 $\nu$ 与双线性型
$$
 a(w,v)=D\int_\Omega\big[(1-\nu)\nabla^2w:\nabla^2v+\nu\Delta w\,\Delta v\big].
$$
取 $\Omega=(0,L)\times(0,W)$，四边简支。直边若 $w=0$，沿边二阶导也为零；因而 $\mathsf M_{nn}=D(w_{nn}+\nu w_{tt})=D\Delta w$，第二个边缘条件可写为 $\Delta w=0$。这个等价式只在直边且首条条件已满足时成立。弱式空间为 $\mathcal V=H^2(\Omega)\cap H^1_0(\Omega)$，只把 $w=0$ 作为已固定的边界迹。

设 $m,n$ 为正整数，
$$
 e_{mn}(x,y)=\frac2{\sqrt{LW}}\sin(m\pi x/L)\sin(n\pi y/W),\qquad
 \lambda_{mn}=(m\pi/L)^2+(n\pi/W)^2.
$$
每个 $e_{mn}$ 都在边上为零且 $\Delta e_{mn}=-\lambda_{mn}e_{mn}$，所以两条经典条件都满足。

**命题 33.1（矩形简支板的模态刚度）。** $a(e_{mn},e_{k\ell})=D\lambda_{mn}^2\mathbf1_{\{m=k,n=\ell\}}$。有限正弦和在 $\mathcal V$ 中稠密；因此对 $q\in L^2(\Omega)$，板的唯一弱解满足 $w_{mn}=q_{mn}/(D\lambda_{mn}^2)$，其中下标表示正弦系数。

**证明。** $xx,yy$ 导数分别把正弦模态乘以 $-(m\pi/L)^2,-(n\pi/W)^2$。$xy$ 导数把两条正弦都变为余弦，并乘 $(m\pi/L)(n\pi/W)$；这些余弦在正整数索引上有相同的正交归一。于是 Hessian 内积只在相同模态非零，且其值是 $(m\pi/L)^4+2(m\pi/L)^2(n\pi/W)^2+(n\pi/W)^4=\lambda_{mn}^2$。Laplace 内积也给 $\lambda_{mn}^2$，合并后泊松比在该对角因子中消掉。

对任意 $v\in\mathcal V$，利用 $v,e_{mn}$ 都有零边界迹，两次弱分部积分给 $\langle\Delta v,e_{mn}\rangle=-\lambda_{mn}\langle v,e_{mn}\rangle$。所以 $\sum_{m,n}\lambda_{mn}^2|v_{mn}|^2=\|\Delta v\|_2^2<\infty$。有限正弦和的 $H^2$ 范数可用相同的导数正交关系控制，因而部分和在 $H^2$ 中是 Cauchy 列；其 $L^2$ 极限是 $v$，即得所需稠密性。逐模态算系数后，$\sum\lambda_{mn}^2|w_{mn}|^2<\infty$ 保证所得到的级数在 $\mathcal V$ 中，稠密性把弱式从有限和延伸过去；全零载荷的每个模态为零，故唯一。$\square$

## 33.2　点取值是有界载荷，响应级数不发散

**定理 33.2（内点载荷的 Green 函数）。** 若 $p\in\Omega$、载荷为 $F\delta_p$，则唯一弱解是
$$
 w(x)=\frac F D\sum_{m,n\ge1}
       \frac{e_{mn}(p)e_{mn}(x)}{\lambda_{mn}^2}.
 \tag{33.1}
$$
该级数一致绝对收敛，且满足 $a(w,v)=F v(p)$。

**证明。** 因 $|e_{mn}|\le 2/\sqrt{LW}$ 且 $\lambda_{mn}\ge c(m^2+n^2)$，有 $\sum\sup_\Omega|e_{mn}|^2/\lambda_{mn}^2<\infty$：按 $\max(m,n)=j$ 分层，每层有 $2j-1$ 项，每项是 $O(j^{-4})$。因此对 $v\in\mathcal V$，Cauchy–Schwarz 不等式将 $\sum |v_{mn}|\,\sup_\Omega|e_{mn}|$ 控制在常数乘 $(\sum\lambda_{mn}^2|v_{mn}|^2)^{1/2}$ 以内。级数给出连续代表，并使点取值成为有界线性泛函。另一方面，(33.1) 的系数的加权平方和等于 $F^2 D^{-2}\sum |e_{mn}(p)|^2/\lambda_{mn}^2<\infty$，确实代表 $\mathcal V$ 元素；直接估计又给一致绝对收敛。用有限模态验证弱式，再由稠密性推广即可。$\square$

Green 核在场点和载荷点交换时不变，这从分子的乘积立刻可见。特别地，净荷载 $F\ne0$ 时，$F w(p)>0$，因为它是 $F^2/D$ 乘一个正级数；首个模态在内点就不为零。弯曲能等于 $\tfrac12 Fw(p)$，所以理想点载荷没有造成无穷弯曲能。

## 33.3　局部尖峰在二阶导，不在位移本身

**命题 33.3（点附近的二阶奇性）。** 固定一个长度单位 $\ell>0$，令 $r=|x-p|$。在载荷点附近，
$$
 w(x)=\frac{F}{8\pi D}r^2\log(r/\ell)+w_{\rm sm}(x),
 \tag{33.2}
$$
其中 $w_{\rm sm}$ 光滑。若 $F\ne0$，$w$ 与一阶导有连续极限，但 $\Delta w=\frac{F}{2\pi D}\log(r/\ell)+O(1)$ 无界。

**证明。** 在 $r>0$，有 $\Delta[r^2\log(r/\ell)]=4[\log(r/\ell)+1]$。分部积分时，$r^2\log(r/\ell)$ 和其径向导数在半径 $\epsilon$ 的圆上分别为 $O(\epsilon^2|\log\epsilon|)$ 与 $O(\epsilon|\log\epsilon|)$，边缘项趋于零，所以这个第一次求 Laplace 在分布上不额外带点质量。而 $\Delta\log(r/\ell)=2\pi\delta_p$，其系数由小圆上法向导数的周长积分 $2\pi\epsilon/\epsilon$ 得到。于是 $\Delta^2[r^2\log(r/\ell)/(8\pi)]=\delta_p$。将这一局部基本解从 (33.1) 所代表的分布解减去，余项双调和；先对其 Laplace 用 Weyl 引理，再用局部 Poisson 正则性，可知余项光滑。$r^2\log r$ 与其梯度在点处都趋于零，对挠度取 Laplace 并代入刚才的公式，即得无界对数。$\square$

对数虽然无界，却在二维的小圆内平方可积：$\int_0^\epsilon r(\log r)^2\,dr<\infty$。因此有限弯曲能与局部曲率尖峰不矛盾。真实载荷若分布在一个小区域而不是落在数学点上，模型中的这一奇性也需要按载荷分布重新分析。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　正弦荷载只会激发本身吗。** 令 $q(x,y)=Q e_{23}(x,y)$，求 $w$ 和弯曲能，核对其经典边缘条件。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　中心点载荷能激发哪些模态。** 将载荷放在 $p=(L/2,W/2)$，找出系数为零的索引，写出 $w(p)$ 的正项级数。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　哪个积分读出对数的点质量。** 对紧支撑光滑函数在去掉半径 $\epsilon$ 小圆的区域做分部积分，求 $\Delta\log(r/\ell)$。说明为何对 $r^2\log(r/\ell)$ 做第一次 Laplace 时没有同样的点质量。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　同形的板放大后，点位移放大多少。** 把矩形及中心载荷的位置按倍率 $s>0$ 同时放大，保持 $D,F$ 不变。用 (33.1) 证明中心挠度的精确缩放关系。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　互换加载点与读数点会怎样。** 不逐项求和，直接将两个单位点载荷的弱解互作试验函数，证明位移 Green 核互易；再从对角项推出非零点荷载的正做功。

</div>

[查看习题解答](SOLUTIONS.md#第三十三章)

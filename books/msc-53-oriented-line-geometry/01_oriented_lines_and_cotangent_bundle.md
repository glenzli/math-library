# 第一章　用垂足和方向给直线编号

把直尺架在空间中，沿给定方向推它一段，就得到一条有向直线的另一份点坐标。若只想记录直线，沿着它挪动所造成的坐标变化应当被消去。我们可以从原点向直线放一根最短的垂线，取交点代表这一整条线。接下来让直尺转动并挪动，垂足与方向就各有两项自由度。把垂足和方向的变化配对，可以同时读出这些自由度，还能直接检查转动或平移整张图时，这份配对怎样变动。

## 1.1 沿线挪动留下同一个垂足

设 $\mathbb R^3$ 带标准欧氏内积 $x\cdot y$。记单位球面为 $S^2$。有向仿射直线可由 $(x,n)$ 表示，其中 $x\in\mathbb R^3$ 为任意线上点，$n\in S^2$ 为单位正向。代表 $(x,n)$ 与 $(x+tn,n)$ 给出同一条有向线。所有有向线的集合记为 $\mathcal L$。

**命题 1.1（垂足坐标）。** 每条有向线惟一由一对 $(n,q)$ 确定，其中 $n\in S^2$、$q\cdot n=0$。对应的直线为 $\{q+tn:t\in\mathbb R\}$，方向为 $n$。点 $q$ 是线上离原点最近的点，并由任一代表给出
$$
q=x-(x\cdot n)n.
$$
有向直线空间由此成为四维流形。利用内积，可将它识别为 $T^*S^2$，其中 $(n,q)$ 对应于基点 $n$ 和协向量 $\xi\mapsto q\cdot\xi$。

**证明。** 写 $x=q+(x\cdot n)n$ 即得存在，且把 $x$ 改为 $x+tn$ 时，所得 $q$ 不变。对线上点 $q+tn$，其平方长度为 $|q|^2+t^2$，所以极小点唯一且是 $q$。由 $T_nS^2=n^\perp$，所有对 $(n,q)$ 正好组成 $TS^2$。更明确地，$(x,n)\mapsto((n,q),x\cdot n)$ 是到 $TS^2\times\mathbb R$ 的微分同胚，逆由 $(n,q,t)\mapsto(q+tn,n)$ 给出。沿线更换代表只改变最后的实坐标，故取商后得到上述光滑四维流形。最后，内积在每个 $n^\perp$ 上给出到对偶空间的线性同构，它及其逆在局部光滑标架中光滑，遂得到余切丛识别。

例如，经过 $(1,2,3)$ 且沿 $e_3=(0,0,1)$ 正向的直线，垂足为 $(1,2,0)$。方向固定时，任一垂足都在同一个垂直平面中。反过来，垂足固定为 $0$ 时，方向可以是整个球面上的任一点。

## 1.2 垂足与方向微分的配对

**命题 1.2（典范一形式与辛形式）。** 对 $(n,q)$ 处切向量 $(\dot n,\dot q)$，定义
$$
\theta_{(n,q)}(\dot n,\dot q)=q\cdot\dot n,\qquad
\omega=-d\theta .
$$
在命题 1.1 的识别下，$\theta$ 是余切丛的一形式。$\omega$ 闭且非退化，所以是 $\mathcal L$ 的辛形式。

**证明。** 余切丛投影为 $\pi:T^*S^2\to S^2$，其典范一形式在协向量 $\eta$ 处把 $V$ 送到 $\eta(d\pi V)$。代入 $\eta(\xi)=q\cdot\xi$，得到所写的公式。取球面的局部坐标 $u=(u^1,u^2)$，把方向写成 $n(u)$，并设 $p_i=q\cdot\partial_i n$。由于 $\partial_1 n,\partial_2 n$ 是 $n^\perp$ 的一组基，$(u^1,u^2,p_1,p_2)$ 给出局部丛坐标。在这些坐标中，
$$
\theta=p_1\,du^1+p_2\,du^2,\qquad
\omega=du^1\wedge dp_1+du^2\wedge dp_2 .
$$
若一个切向量与所有切向量在 $\omega$ 下配对为零，先与两个纤维坐标向量配对，再与两个底坐标向量配对，四个坐标分量都为零。$\omega$ 闭由 $d^2=0$ 得出。

把公式写回环境空间，对两切向量 $(\dot n,\dot q)$ 和 $(\delta n,\delta q)$ 有
$$
\omega\bigl((\dot n,\dot q),(\delta n,\delta q)\bigr)
=\dot n\cdot\delta q-\delta n\cdot\dot q.
$$
这里的切向量满足由 $|n|^2=1$ 与 $q\cdot n=0$ 微分得到的约束，等式是 $\sum_j dn_j\wedge dq_j$ 在这些切向量上的取值。

## 1.3 转动和平移整张图

**命题 1.3（刚体运动的作用）。** 旋转 $R$ 在 $\mathcal L$ 上诱导 $(n,q)\mapsto(Rn,Rq)$ 并保持 $\theta$。平移 $x\mapsto x+a$ 诱导
$$
T_a(n,q)=\bigl(n,q+a-(a\cdot n)n\bigr),\qquad
T_a^*\theta=\theta+d(a\cdot n).
$$
因此两类运动都保持 $\omega$。

**证明。** 旋转保持内积和原点，所以方向、垂足同时乘 $R$，$(Rq)\cdot d(Rn)=q\cdot dn$。平移后可取 $q+a$ 为线上点，把它正交投影到 $n^\perp$ 就给出新垂足。因 $n\cdot dn=0$，拉回后与 $dn$ 配对的增量恰为 $a\cdot dn=d(a\cdot n)$。再取外微分，所加的全微分对 $\omega$ 无影响。

## 1.4 练习

<div data-mb-exercise="olg01-nearest-point">

**1.1　斜直线的垂足。** 一条直线经过 $(1,2,0)$，正向与 $(0,1,1)$ 相同。求单位方向及垂足。将直线平移 $(0,1,0)$ 后，再求垂足并检验它在新直线上且与方向垂直。

</div>

<div data-mb-exercise="olg01-line-moment">

**1.2　用力矩还原直线。** 对线上点 $x$ 取 $m=x\times n$。证明 $m$ 与 $x$ 的选择无关，求出从 $(n,m)$ 恢复 $q$ 的公式，并写出平移 $a$ 后的 $m$。

</div>

<div data-mb-exercise="olg01-spherical-coordinates">

**1.3　球坐标中的一形式。** 在避开两极的球面局部图，取 $n=(\sin\varphi\cos\psi,\sin\varphi\sin\psi,\cos\varphi)$。令 $e_\varphi=\partial_\varphi n$、$e_\psi=(\sin\varphi)^{-1}\partial_\psi n$，写 $q=Ae_\varphi+Be_\psi$。求 $\theta,\omega$ 关于 $\varphi,\psi,A,B$ 的表达式。

</div>

<div data-mb-exercise="olg01-reverse-orientation">

**1.4　把箭头反向。** 写出反向映射 $J$ 在 $(n,q)$ 坐标中的表示，计算 $J^*\theta$ 和 $J^*\omega$。若把每条有向直线和它的反向直线视为同一条无向直线，这个 $\omega$ 能否由无向直线空间上的二形式拉回？

</div>

<div data-mb-exercise="olg01-homothety">

**1.5　从原点等比放大。** 设 $r>0$。等比变换 $x\mapsto rx$ 如何作用在 $(n,q)$ 上？计算拉回的 $\theta$ 与 $\omega$，并判断何时该变换保持 $\omega$。

</div>

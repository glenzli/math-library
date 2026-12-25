# 第三十六章　同时估几个正态均值，为什么适当向零收反而更准

同一台仪器给出一组读数。如果只估其中一个均值，直接使用对应读数很自然；若目标改成多个坐标的平方误差之和，逐坐标照抄却并不总是最好的。本章在已知同方差的模型中推导 James–Stein 缩减，检查三维门槛从何而来，再去除极小读数时方向翻转的问题。

## 36.1 均值风险中的一项交叉乘积

设 $X\sim N_p(\theta,\sigma^2 I_p)$，$\sigma^2>0$ 已知，$\theta\in\mathbb R^p$ 未知。按总平方误差衡量估计量 $\delta$，
$$
 R(\theta,\delta)=\mathbb E_\theta\|\delta(X)-\theta\|^2 .
$$
直接照抄 $X$ 的风险恒为 $p\sigma^2$。把估计写成 $\delta(X)=X+g(X)$，则
$$
 R(\theta,\delta)=p\sigma^2+\mathbb E_\theta\|g(X)\|^2
          +2\mathbb E_\theta[(X-\theta)\cdot g(X)].
$$
第二项是改动读数的成本；若第三项够负，则风险会下降。

**引理 36.1（高斯分部积分与风险）。** 对本章下述光滑或分段光滑的向量场 $g$，
$$
 \mathbb E_\theta[(X-\theta)\cdot g(X)]
 =\sigma^2\mathbb E_\theta\operatorname{div}g(X),\qquad
 \operatorname{div}g(x)=\sum_{j=1}^p\partial_j g_j(x).
 \tag{36.1}
$$
因而 $p\sigma^2+\|g(X)\|^2+2\sigma^2\operatorname{div}g(X)$ 是风险的无偏估计。

**证明。** 正态密度 $\varphi_\theta$ 满足 $\nabla\varphi_\theta(x)=-(x-\theta)\varphi_\theta(x)/\sigma^2$。在去掉原点附近小球、再用大球截住无穷远的区域作分部积分；遇到分段处，可在两侧分别积分。下节用到的场在无穷远至多多项式增长，高斯密度令远端边界项消失；在原点至多为常数乘 $1/\|x\|$，小球边界项至多常数乘 $r^{p-2}$，在 $p>2$ 时也消失。若场穿过一个球面时连续，两侧边界项正好抵消。并且 $\|g\|^2$ 及 $\operatorname{div}g$ 在下节最坏为 $O(\|x\|^{-2})$，当 $p>2$ 时局部可积，可取极限。代回上述风险分解即得结论。

## 36.2 用同一个缩减量，但让它随总读数变化

记 $r=\|x\|$，对常数 $a\ge0$ 取
$$
 \delta_a(x)=\left(1-\frac a{r^2}\right)x \quad (r>0),
 \qquad \delta_a(0)=0.
$$
这不是固定比例地缩短所有读数；当总长度大时改动更小。对 $g(x)=-a x/r^2$ 直接求导，
$$
  \|g(x)\|^2=\frac{a^2}{r^2},\qquad
  \operatorname{div}g(x)=-\frac{a(p-2)}{r^2}.
$$

**定理 36.2（James–Stein 风险）。** 若 $p\ge3$，则
$$
 R(\theta,\delta_a)=p\sigma^2+
      \{a^2-2a\sigma^2(p-2)\}\mathbb E_\theta[\|X\|^{-2}].
 \tag{36.2}
$$
对所有 $\theta$ 同时以 $a_*=\sigma^2(p-2)$ 使这个族内风险最小；当 $0<a<2a_*$ 时，风险对每个 $\theta$ 都严格小于 $p\sigma^2$。

**证明。** 直接使用（36.1）。逆平方在原点的积分由 $\int_0^1r^{p-3}dr$ 控制，在外部不超过 1，因此期望有限且为正。风险中唯一随 $a$ 变化的括号是一个二次式，顶点和负值范围给出结论。

当 $\theta=0$，$\|X\|^2/\sigma^2\sim\chi_p^2$。由 Gamma 密度积分，$\mathbb E_\theta\|X\|^{-2}=1/[\sigma^2(p-2)]$，此时 $a_*$ 的风险为 $2\sigma^2$，而直接用 $X$ 的风险为 $p\sigma^2$。改进针对总风险，并不声称每一个坐标作为单独问题都优于其直接读数。

$p=1,2$ 时不能简单代用（36.2）。更具体地，任何 $a>0$ 的原始缩减量在原点附近都有长度约为 $a/r$，真值是固定向量，平方误差仍发散如 $r^{-2}$；高斯密度在小球内有正下界，故这些低维的风险整个发散。这里的“三维”不是把一个系数算成零就可以绕过的门槛。

## 36.3 不让缩减穿过零

当 $r^2<a$，原式会将方向反过来。设
$$
 \delta_a^+(x)=\left(1-\frac a{\|x\|^2}\right)_+x,\qquad
 \delta_a^+(0)=0,\qquad (u)_+=\max(u,0).
$$
若 $a>0,p\ge3$，它对每个 $\theta$ 的风险都严格小于 $\delta_a$。证明不必先算一个复杂积分。给定 $\|X\|=r<\sqrt a$，写 $b=a/r^2-1>0$，原式输出 $-bX$，新式输出零。条件损失之差是
$$
 \mathbb E_\theta[\|-bX-\theta\|^2-\|\theta\|^2\mid \|X\|=r]
 = b^2 r^2+2b\,\mathbb E_\theta[\theta\cdot X\mid \|X\|=r].
$$
球面上 $X/r=u$ 的条件密度相对于均匀面积与 $\exp((r/\sigma^2)\theta\cdot u)$ 成正比。把 $u$ 与 $-u$ 配成对，两点对 $\theta\cdot X$ 的加权和非负，因为 $s(e^{ts}-e^{-ts})\ge0$（$t>0$）。所以右边严格为正，而这一小球有正概率；球外两个估计完全相同。

正部估计的向量场在 $r^2<a$ 为 $g(x)=-x$，在外部为 $-ax/r^2$，二者在 $r=\sqrt a$ 连续。因此风险无偏读数可用（36.1）逐侧写成
$$
 \widehat R_a^+(x)=
 \begin{cases}
  r^2-p\sigma^2,&r^2<a,\\[2pt]
  p\sigma^2+\{a^2-2a\sigma^2(p-2)\}/r^2,&r^2>a .
 \end{cases}
 \tag{36.3}
$$
球面值不影响期望。这个读数个别时候可以是负数；无偏说的是它的期望，不是说它必须逐次等于非负损失。下一章把缩减移到固定子空间，并检查看到的方差若也是估计的，常数应怎样重算。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 对 $g_j(x)=-ax_j/r^2$ 逐坐标求偏导，再求和；具体是哪一项把 $p$ 改成了 $p-2$？

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 若 $p=5,\sigma^2=2,\theta=0$，计算 $a_*$、直接估计的风险及最优原始缩减的风险。计算中可以使用 $\chi_p^2$ 的 Gamma 密度。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 证明 $p=2,a>0$ 时，原始 $\delta_a$ 的风险对任何固定 $\theta$ 都无限；给出原点附近明确的逆平方下界。为什么这一发散论证不适用于正部估计？

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 令 $p=4,\sigma^2=1,a=2$。分别计算 $r^2=1$ 和 $r^2=4$ 时的（36.3）。为什么其中一个读数为负并不矛盾？

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 若要求估计量对所有平移满足 $\delta(x+h)=\delta(x)+h$，证明直接使用 $X$ 在这个类中有最小风险。为何这不与定理 36.2 冲突？

</div>

# 第九章　近心点藏在初始速度的哪个方向

知道轨道是一条椭圆，还没有说它的长轴朝哪边。面积率决定绕行方向，能量决定椭圆的尺度；它们一起仍不能从一组任意位置和速度直接看出近心点。本章构造一个会指向近心点的守恒向量，并顺手解释一个反直觉的现象：位置沿圆锥曲线运动，速度向量的末端却沿一个圆走。最后用这个向量区分真正的近心点旋转和只改变绕行快慢的扰动。

## 9.1 一条向量恒等式给出轨道朝向

沿用[第三章](03_inverse_square_orbits_and_conics.md)的二体模型，写 $\mathbf v=\dot{\mathbf r}$、$\rho=\|\mathbf r\|>0$、$\mathbf n=\mathbf r/\rho$、$\ddot{\mathbf r}=-\kappa\mathbf r/\rho^3$，其中 $\kappa>0$ 为总质量对应的引力参数。用单位约化质量的角动量向量 $\mathbf h=\mathbf r\times\mathbf v$，其模为 $h$，能量 $E=\|\mathbf v\|^2/2-\kappa/\rho$ 也按单位约化质量计。定义无量纲的偏心率向量
$$
\mathbf e=\frac{\mathbf v\times\mathbf h}{\kappa}-\mathbf n.
$$
乘上 $\kappa$ 的版本是 Laplace–Runge–Lenz 向量。这里先不假定 $h>0$。

**命题 9.1（偏心率向量守恒及其恒等式）。** 在非碰撞 Kepler 解上，$\mathbf e$ 为常向量，正交于 $\mathbf h$，并满足
$$
\mathbf e\cdot\mathbf r=\frac{h^2}{\kappa}-\rho,\qquad
\|\mathbf e\|^2=1+\frac{2E h^2}{\kappa^2}.
$$

**证明。** 由中心力，$\dot{\mathbf h}=0$。三重积公式给出
$$
\dot{\mathbf v}\times\mathbf h
=-\frac{\kappa}{\rho^3}\mathbf r\times(\mathbf r\times\mathbf v)
=\kappa\left(\frac{\mathbf v}{\rho}
  -\frac{\mathbf r(\mathbf r\cdot\mathbf v)}{\rho^3}\right)
=\kappa\dot{\mathbf n}.
$$
于是 $\dot{\mathbf e}=0$。正交性来自 $\mathbf h$ 同时正交于 $\mathbf r$ 和叉积 $\mathbf v\times\mathbf h$。由循环标量三重积，$(\mathbf v\times\mathbf h)\cdot\mathbf r=\mathbf h\cdot(\mathbf r\times\mathbf v)=h^2$，给出第一式。再因 $\mathbf v\perp\mathbf h$，
$$
\|\mathbf e\|^2
=\frac{\|\mathbf v\|^2 h^2}{\kappa^2}
  -\frac{2h^2}{\kappa\rho}+1
=1+\frac{2E h^2}{\kappa^2}.
$$

当 $h>0$ 且 $\mathbf e\ne0$ 时，在轨道平面以 $\mathbf e$ 的方向为零角；设 $\nu$ 为相对于此方向的极角，$e=\|\mathbf e\|$。第一式立刻给出
$$
\rho=\frac{h^2/\kappa}{1+e\cos\nu}.
$$
这是第三章所得圆锥曲线，但是此处无需沿轨道确定相位：给定任意时刻的 $(\mathbf r,\mathbf v)$，立刻知道最小半径发生在 $\nu=0$ 的方向。若 $\mathbf e=0,h>0$，半径恒为 $h^2/\kappa$，没有优先选择的近心点。若 $h=0$，非碰撞段上 $\mathbf e=-\mathbf n$、$e=1$，不能据此判成抛物线：上面的公式把会退化为零的 $h^2$ 用作半通径，轨道分类只在非径向时适用。

**例 9.2（此刻在向外走，近心点却不在当前位置的方向）。** 取 $\kappa=1,\mathbf r=(1,0,0),\mathbf v=(1/2,1,0)$。角动量大小为 $1$，能量为 $-3/8$，而 $\mathbf v\times\mathbf h=(1,-1/2,0)$。故 $\mathbf e=(0,-1/2,0)$，近心点在负 $y$ 轴上，距离是 $1/(1+1/2)=2/3$。当前位置径向速度为 $1/2>0$，却不在长轴上。只凭 $\mathbf r$ 的方向无法找到近心点，$\mathbf e$ 则可直接找到。

## 9.2 速度的矢端作圆，而不是沿位置椭圆走

**命题 9.3（Hamilton 的速度圆）。** 设 $h>0$，并令 $J\mathbf a=(\mathbf h/h)\times\mathbf a$，即轨道平面上正向转 $90^\circ$ 的算子。则
$$
\mathbf v=\frac{\kappa}{h}J\mathbf e+\frac{\kappa}{h}J\mathbf n.
$$
因此速度末端位于圆心 $(\kappa/h)J\mathbf e$、半径 $\kappa/h$ 的圆上。若是完整的非碰撞椭圆或圆轨道，末端跑完整个圆；若为抛物线或双曲线，只跑实际半径为正所允许的弧。

**证明。** 在轨道平面上有 $\mathbf v\times\mathbf h=-hJ\mathbf v$，所以 $\mathbf e+\mathbf n=-(h/\kappa)J\mathbf v$。再作用 $J$ 并用 $J^2=-I$，得到公式。因为 $\|\mathbf n\|=1$，第二项的模固定。非碰撞椭圆的极角可绕行整圈，因而扫过圆；无界轨道的极角须留在 $1+e\cos\nu>0$ 的最大允许区间，速度圆的其他部分对应不了正的有限半径。

速度圆与原椭圆在不同的平面坐标含义下出现：前者每一点是一支速度，后者每一点是一处位置。速度圆的圆心不必是零，正因为同一椭圆的近心点速度和远心点速度不同。历史上的表述可见 [Hamilton 1847 年的原文](https://www.maths.tcd.ie/pub/HistMath/People/Hamilton/Hodograph/)。

## 9.3 不是所有小扰动都只改变速度大小

**命题 9.4（偏心率向量的瞬时扰动式）。** 若非碰撞轨道的加速度改为 $\ddot{\mathbf r}=-\kappa\mathbf r/\rho^3+\mathbf a_{\rm p}$，其中 $\mathbf a_{\rm p}$ 是给定的连续附加加速度，仍用当前位置和速度定义 $E,\mathbf h,\mathbf e$。则
$$
\dot E=\mathbf v\cdot\mathbf a_{\rm p},\qquad
\dot{\mathbf h}=\mathbf r\times\mathbf a_{\rm p},\qquad
\dot{\mathbf e}
=\frac{\mathbf a_{\rm p}\times\mathbf h+
        \mathbf v\times(\mathbf r\times\mathbf a_{\rm p})}{\kappa}.
$$
当 $h>0,e>0$ 时，$\mathbf e/e$ 是同一瞬间的无扰动 Kepler 初值所确定的近心点方向；不宣称它就是受扰动轨道未来的实际极小半径位置。

**证明。** 能量导数中 Kepler 加速度的做功与势能导数相消；角动量求导直接丢掉中心力部分。再对 $\mathbf v\times\mathbf h/\kappa-\mathbf n$ 求导，Kepler 项按命题 9.1 与 $\dot{\mathbf n}$ 相消，留下两项。瞬时初值解释来自命题 9.1：冻结这一时刻，解另一个没有附加加速度的初值问题，此向量将成为那个解的守恒向量。

例如若附加加速度为 $b\mathbf n$，其力矩仍为零，但 $\dot{\mathbf e}=-bh\,J\mathbf n/\kappa$ 未必为零。在原近心点方向 $\mathbf n=\mathbf e/e$ 的时刻，导数与 $\mathbf e$ 正交：它可以改变近心点方向的一阶变化率，即使此刻半径极小、径向速度为零，能量的瞬时导数也为零。圆轨道 $e=0$ 则没有可求导的近心点角，宜直接跟踪向量 $\mathbf e$。

## 习题

<div data-mb-exercise="ch09-ex01">

**习题 9.1。** 取 $\kappa=1,\mathbf r=(2,0,0),\mathbf v=(0,1/2,0)$。求 $E,\mathbf h,\mathbf e$，判断此刻在近心点还是远心点，并给出两个极端半径。

</div>

<div data-mb-exercise="ch09-ex02">

**习题 9.2。** 对完整的非圆椭圆轨道，用速度圆求速度大小的最大值、最小值及其乘积，证明乘积恰等于 $-2E$。

</div>

<div data-mb-exercise="ch09-ex03">

**习题 9.3。** 从 $\mathbf v(0)=0,\mathbf r(0)=(r_0,0,0)$、$r_0>0$ 出发。检查其非碰撞段上的 $E,h,\|\mathbf e\|$，解释为何 $e=1$ 并不推出这个运动是抛物线。

</div>

<div data-mb-exercise="ch09-ex04">

**习题 9.4。** 对非碰撞双曲线取 $e=2$，以 $\mathbf e$ 方向为平面正 $x$ 轴，沿正向运动。求两端趋于无穷远时的速度向量极限，并算出它们的夹角。

</div>

<div data-mb-exercise="ch09-ex05">

**习题 9.5。** 假设 $h>0,e>0$，在瞬时 Kepler 近心点处加上径向加速度 $b\mathbf n$。求 $E,e,\mathbf e/e$ 的瞬时导数，说明「能量导数为零」为什么不等于「近心方向不变」。

</div>

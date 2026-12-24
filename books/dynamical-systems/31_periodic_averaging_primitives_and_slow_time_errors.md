# 第三十一章　只在整周期读数，怎样让慢方程再准一阶

一阶平均把每圈的快摆动去掉，但它本身也要在这一圈里向前走。要做二阶修正，不能直接把原方程返回映射的二阶位移抄成慢方程里的新速度：其中一部分已经由一阶慢速度沿途产生。本章把这部分扣掉，发现剩下的项恰好只记录同一圈里先后两次作用不能交换的影响。最后再把圈内的摆动加回来，区分整周期读数和任意时刻读数的精度。

## 31.1　冻结一次状态，只够算返回映射的第一阶

设 $f(t,v)$ 对时间 $T$ 周期且连续、对状态 $v\in\mathbb R^d$ 两次连续可微，$f,D_vf,D_v^2f$ 均全局有界。研究 $\dot x=\epsilon f(t,x)$，其中 $\epsilon>0$ 小；用 $P_\epsilon(v)$ 表示从 $x(0)=v$ 出发的 $x(T)$。记
$$
  F_t(v)=\int_0^t f(s,v)\,ds,\qquad
  A(v)=\frac{F_T(v)}{T},\qquad
  B(v)=\frac1T\int_0^T D_vf(s,v)\,F_s(v)\,ds .
 \tag{31.1}
$$
$F_t$ 是冻结状态后的累计作用，$B$ 则将先前的小位移放回到后来速度的状态导数中。

**命题 31.1（一圈的二阶位移）。** 在所给假设下，
$$
         P_\epsilon(v)=v+\epsilon T A(v)+\epsilon^2 T B(v)+O(\epsilon^3)
 \tag{31.2}
$$
的余项对 $v$ 一致。

**证明。** 以 $M,L,K$ 分别为 $f,D_vf,D_v^2f$ 的统一上界。在 $0\le t\le T$，积分方程给 $\|x(t)-v\|\le\epsilon Mt$，再把实际状态和冻结状态作比较得
$$
    \|x(t)-v-\epsilon F_t(v)\|\le
                  \tfrac12\epsilon^2 LMt^2 .
$$
在固定状态 $v$ 处对 $f(s,x(s))$ 作一次 Taylor 展开；替换线性项中的 $x(s)-v$ 为 $\epsilon F_s(v)$ 只带来上述二阶误差，而二次余项有 $\tfrac12 K\epsilon^2 M^2s^2$ 的界。积分后再乘 $\epsilon$，总余项不超过 $\epsilon^3(L^2M+KM^2)T^3/6$，得到 (31.2)。$\square$

[第三十章](30_adjoint_phase_response_and_finite_time_forcing.md)求固定短窗中的一阶相位响应；本章从多次重复同一周期的角度继续，目标是找到一个可代替许多次返回操作的慢方程，而不是只记录一圈的净位移。

## 31.2　扣掉慢方程自己已经走出的那段二阶位移

**定理 31.2（与二阶返回映射匹配的慢方程）。** 令
$$
 C(v)=B(v)-\frac{T}{2}DA(v)A(v),\qquad
          \dot y=\epsilon A(y)+\epsilon^2 C(y).
 \tag{31.3}
$$
取 $y(0)=x(0)$。对固定 $H>0$，在所有 $nT\le H/\epsilon$ 的整周期读数上，
$$
       \|x(nT)-y(nT)\|=O_H(\epsilon^2).
 \tag{31.4}
$$
修正向量场可写成先后作用的差：
$$
 C(v)=\frac1{2T}\int_0^T\int_0^s
   [D_v f(s,v)f(r,v)-D_vf(r,v)f(s,v)]\,dr\,ds .
 \tag{31.5}
$$

**证明。** $A$ 二阶导数有界，$B,C$ 有界且 Lipschitz，故慢方程有唯一解。固定起点 $v$，在一圈内，$y(t)-v=\epsilon tA(v)+O(\epsilon^2)$，由积分方程和有界性直接得到。在速度的 $A(y)$ 项作一次 Taylor 展开、在 $C(y)$ 项用 Lipschitz 估计，慢方程的一圈增量为
$$
     \epsilon T A(v)+\epsilon^2
           \left(TC(v)+\frac{T^2}{2}DA(v)A(v)\right)
            +O(\epsilon^3).
$$
因此取 (31.3)，两种一圈映射的差就只剩 $O(\epsilon^3)$，而不是把 $B$ 整个当作第二阶速度。原方程的时间 $T$ 映射有 Lipschitz 常数 $e^{\epsilon LT}$，由两条解相减并用 Gronwall 不等式可见；由于时间周期性，每次整圈用同一个映射。误差 $d_n=\|x(nT)-y(nT)\|$ 于是满足 $d_{n+1}\le e^{\epsilon LT}d_n+K_1\epsilon^3$，其中 $K_1$ 是一致的单圈误差常数。迭代至 $nT\le H/\epsilon$ 得 $d_n\le K_1\epsilon^3 n e^{LH}=O_H(\epsilon^2)$。最后，$TDA\,A$ 是 $D_vf(s,v)f(r,v)$ 在方形 $[0,T]^2$ 上的积分除以 $T$；把这个方形拆为两个三角形，并将一边的 $r,s$ 交换，代回 (31.3) 即得 (31.5)。$\square$

式 (31.5) 是两个时刻向量场的 Lie 括号在一个三角区的平均，符号顺序以显式公式为准。若各时刻只是同一向量场乘不同标量，方括号中两项相同，二阶修正消失。原方程每圈的二阶位移仍可不为零，那时它已经包含在一阶慢方程的自身流动中。

**例 31.3（同一个周期里，缓慢横移让上下摆动留下净移量）。** 取 $\dot x=\epsilon,\ \dot z=\epsilon x\sin t$，周期 $T=2\pi$。直接积分给 $x=x_0+\epsilon t$，而
$$
 z(t)-z_0=\epsilon x_0(1-\cos t)+\epsilon^2(\sin t-t\cos t).
$$
一圈后竖直增量为 $-T\epsilon^2$。这里 $A=(1,0)$，$DA=0$；用 (31.5) 的竖直分量 $\sin s-\sin r$ 也得到 $C=(0,-1)$。线性模型不满足全局幅值有界，但此例用精确解核算；也能在任意给定的有界状态区间内单独应用上述有限慢时间估计。

## 31.3　整周期之间还要补回快振动

**命题 31.4（补上圈内位移后恢复统一精度）。** 写 $t=nT+s$、$0\le s<T$，并设 $W_s(v)=F_s(v)-sA(v)$。定义
$$
            \widetilde x(t)=y(t)+\epsilon W_s(y(t)).
 \tag{31.6}
$$
则 $t\le H/\epsilon$ 时，$\|x(t)-\widetilde x(t)\|=O_H(\epsilon^2)$ 一致成立。$W_0=W_T=0$，所以这个修正在读数时刻不改已匹配的值。

**证明。** 记 $x_n=x(nT)$、$y_n=y(nT)$。在剩余一小段内，周期性和冻结状态的首阶估计给 $x(t)=x_n+\epsilon F_s(x_n)+O(\epsilon^2)$。同样由慢方程得 $y(t)=y_n+\epsilon sA(y_n)+O(\epsilon^2)$。由有界状态导数，$W_s$ 在 $s\in[0,T]$ 上一致 Lipschitz，故将 (31.6) 的 $W_s(y(t))$ 换成 $W_s(y_n)$ 只产生 $O(\epsilon^2)$。现在 $\widetilde x(t)=y_n+\epsilon F_s(y_n)+O(\epsilon^2)$，用 (31.4) 和 $F_s$ 的统一 Lipschitz 界得到结论。$\square$

周期平均的进一步理论参见 [Sanders、Verhulst 与 Murdock 的专著](https://doi.org/10.1007/978-0-387-48918-6)。上面的精度账本只覆盖固定的慢时间 $H$，并没有将 $O(\epsilon^2)$ 的误差自动延伸到无限多圈。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1（没有快周期变化，还需要二阶修正吗）。** 设 $f(t,v)=g(v)$ 与时间无关。分别求 $A,B,C$，解释为什么 $B$ 一般不为零而真正的慢方程修正却为零。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2（同一方向的推力可以共用一个时钟）。** 对有界 Lipschitz 光滑场 $g$，取 $f(t,v)=(2+\cos t)g(v)$，周期 $2\pi$。用交换子求 $C$，再以时间重参数化精确核对原方程与慢方程的整周期读数。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3（交换两段作用，平均速度没变，二阶修正变了）。** 平面中以两单位时间为一周期，先用场 $u(x,z)=(1,0)$ 一单位、再用 $v(x,z)=(0,x)$ 一单位，速度均乘 $\epsilon$。直接求返回映射，和交换两段后的返回映射比较。再求两种顺序的 $A,C$。本题用分段解就能核对，不需调用时间光滑性假设。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4（整圈准确，不等于半圈准确）。** 对 $\dot x=\epsilon(1+\cos t)$ 求 $A,C$ 和慢解。给一个非整周期时刻，它与真解的差恰为 $\epsilon$；再用 (31.6) 修正，检查这一例是否精确。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5（把允许的初值误差写进逐圈误差证书）。** 在定理 31.2 中改为 $\|x(0)-y(0)\|\le K_0\epsilon^2$，已知两种单圈映射最多相差 $K_1\epsilon^3$。给出所有 $nT\le H/\epsilon$ 的显式误差上界，并说明若初值只保证 $O(\epsilon)$，同样的结论还成立吗？

</div>

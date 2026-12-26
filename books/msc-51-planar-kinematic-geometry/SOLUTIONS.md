# 习题解答

## 第一章

<div data-mb-solution="kg01-two-points-and-orientation-solution" data-mb-for="kg01-two-points-and-orientation">

**1.1　同样两处标记，两种定向。** 不论取 $az+b$ 还是 $a\overline z+b$，在 $0$ 和 $1$ 处都分别给出 $b$ 和 $a+b$。由给定像得 $b=2+i$、$a=i$。保向变换为 $T(z)=iz+2+i$，所以 $T(i)=1+i$。它的固定点为

$$
\frac{2+i}{1-i}=\frac{1+3i}{2}.
$$

反向变换为 $F(z)=i\overline z+2+i$，给出 $F(i)=3+i$。系数模长为一，且反向变换用了复共轭，故两种定向的要求均满足。系数已由两处标记强制确定，所以各自唯一。

</div>

<div data-mb-solution="kg01-half-turns-compose-solution" data-mb-for="kg01-half-turns-compose">

**1.2　两次半转的位移。** 半转的旋转因子为 $-1$，故 $H_p(z)=2p-z$，$H_q(z)=2q-z$。因此

$$
(H_q\circ H_p)(z)=z+2(q-p),\qquad (H_p\circ H_q)(z)=z+2(p-q).
$$

两者是沿相反向量的平移。它们一致恰当 $2(q-p)=2(p-q)$，即 $p=q$。这时两次半转复合成恒等变换。

</div>

<div data-mb-solution="kg01-coordinate-conjugation-solution" data-mb-for="kg01-coordinate-conjugation">

**1.3　换一套坐标。** 先从 $w$ 恢复 $z=(w-d)/c$，再做 $T_{a,b}$ 并换回 $w$ 坐标，得到

$$
(S\circ T_{a,b}\circ S^{-1})(w)=a w+c b+(1-a)d.
$$

旋转因子还是 $a$。若 $a\ne1$，新中心为 $[c b+(1-a)d]/(1-a)=c[b/(1-a)]+d$，即将原中心送入新坐标得到的点。若 $a=1$，则新运动为平移，位移变为 $c b$。坐标平移项 $d$ 同时加在每个起点和终点上，因此在位移中抵消。

</div>

<div data-mb-solution="kg01-commuting-rotations-solution" data-mb-for="kg01-commuting-rotations">

**1.4　旋转何时可交换。** 两运动分别为 $T_{a,(1-a)p}$ 与 $T_{c,(1-c)q}$。两种复合次序的旋转因子都是 $ac$。将先执行中心 $q$ 的复合的平移项减去相反次序的平移项，得到

$$
a(1-c)q+(1-a)p-c(1-a)p-(1-c)q=(1-a)(1-c)(p-q).
$$

因为 $1-a$ 和 $1-c$ 都不为零，差为零恰当 $p=q$。由标准形参数的唯一性，差为零正是两种复合相等。

</div>

<div data-mb-solution="kg01-iterating-motion-solution" data-mb-for="kg01-iterating-motion">

**1.5　反复执行同一个运动。** 第一次执行将 $z-p$ 乘以 $a$，下一次仍对同一个中心测量，所以归纳得到第 $n$ 次执行后为 $p+a^n(z-p)$，其中 $n$ 为正整数。该运动是恒等变换当且仅当 $a^n=1$。如果 $a=e^{i\phi}$，这个条件等价于 $n\phi\in2\pi\mathbb Z$，因此存在这样的正整数当且仅当 $\phi/(2\pi)$ 是有理数。平移 $z\mapsto z+b$ 的 $n$ 次复合为 $z+n b$，所以只有 $b=0$ 时才能在有限正次数后得到恒等变换。

</div>

## 第二章

<div data-mb-solution="kg02-real-scaling-solution" data-mb-for="kg02-real-scaling">

**2.1　为何只能乘实数。** 以 $u=1+i$、$v=2$ 代入，得到 $a=(1+i)/(1-i)=i$、$b=2/(1-i)=1+i$。固定点为 $b/(1-a)=(1+i)/(1-i)=i$。同时乘以 $-2$ 时两个商都不变，因此仍是同一个运动。若同时乘以 $i$，共轭分母则乘以 $-i$，两个商都乘以 $-1$，运动变为 $z\mapsto -iz-1-i$。这是不同的运动。实射影的比例规则正好允许前一种改动，并将后一种区别开来。

</div>

<div data-mb-solution="kg02-intersection-of-motion-lines-solution" data-mb-for="kg02-intersection-of-motion-lines">

**2.2　两条运动线的交点。** 第一条运动线为 $v=2\overline u$，第二条为 $v=(2+i)\overline u-u$。两式相减得 $u=i\overline u$。令 $u=x+iy$，则右边为 $y+ix$，所以 $x=y$。取 $u=1+i$ 得 $v=2-2i$，而所有非零解都是它的实比例代表。因此交点为 $[1+i:2-2i]$，对应运动 $z\mapsto iz+2$。

若改成 $1\mapsto2+2i$，则相减得到 $u=2i\overline u$。取模得 $|u|=2|u|$，所以只能有 $u=0$，第一条直线方程进一步给 $v=0$。零向量不代表射影点，故此时两条射影直线不相交。

</div>

<div data-mb-solution="kg02-pair-from-projective-line-solution" data-mb-for="kg02-pair-from-projective-line">

**2.3　从直线反求一对位置。** 两个生成向量的第一坐标为 $1,i$，是实线性无关的。所以 $W$ 中只有零向量的第一坐标为零，其射影直线与 $E$ 不交。将第二坐标视为第一坐标的实线性函数 $f$，则 $f(1)=2+i$、$f(i)=3-i$。依定理 2.2，

$$
\alpha=\tfrac12\bigl((2+i)-i(3-i)\bigr)=\tfrac12-i,\qquad
\beta=\tfrac12\bigl((2+i)+i(3-i)\bigr)=\tfrac32+2i.
$$

因此 $f(u)=\alpha u+\beta\overline u$ 对应 $p=-\alpha=-1/2+i$、$q=\beta=3/2+2i$。第一个生成向量代表 $z\mapsto z+2+i$，代入 $p$ 得 $p+2+i=3/2+2i=q$，与求得的点对应一致。

</div>

<div data-mb-solution="kg02-line-meeting-exceptional-solution" data-mb-for="kg02-line-meeting-exceptional">

**2.4　直线遇到例外集。** 实线性组合为 $\lambda(1+i,1)+\mu(0,2i)$。第一坐标为零当且仅当 $\lambda=0$，此时唯一射影交点为 $[0:2i]=[0:i]$。当 $\lambda\ne0$ 时除以它，得到 $[1+i:1+2it]$，其中 $t=\mu/\lambda$。故所有有效点的旋转因子都是 $(1+i)/(1-i)=i$，而

$$
b=\frac{1+2it}{1-i}=\frac{1+i}{2}+t(-1+i).
$$

这个旋转因子从不等于 $1$，因此该直线不包含恒等变换。

</div>

<div data-mb-solution="kg02-composition-in-homogeneous-coordinates-solution" data-mb-for="kg02-composition-in-homogeneous-coordinates">

**2.5　直接在运动坐标里复合。** 将 $\Psi(B)$ 代入 $\Psi(A)$，由 $u,w\ne0$ 得

$$
\Psi(A)\circ\Psi(B)(z)=\frac{u w}{\overline u\,\overline w}z+\frac{u x+v\overline w}{\overline u\,\overline w}.
$$

所以射影代表可以取 $[u w:u x+v\overline w]$。逆运动的旋转因子是 $\overline u/u$，平移项是 $-(\overline u/u)(v/\overline u)=-v/u$，对应 $[\overline u:-v]$。若把原先两代表分别乘以非零实数 $r,s$，新的复合代表两个坐标同时乘以 $rs$，因为实数取共轭不变。将 $A$ 的代表乘以 $r$ 也只会让逆代表同乘以 $r$。因此两种运算都以实射影点为输入。

</div>

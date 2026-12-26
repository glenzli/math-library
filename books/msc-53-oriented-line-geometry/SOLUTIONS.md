# 练习解答

## 第一章　用垂足和方向给直线编号

<div data-mb-solution="olg01-nearest-point-solution" data-mb-for="olg01-nearest-point">

**1.1　斜直线的垂足。** 取 $n=(0,1,1)/\sqrt2$。对 $x=(1,2,0)$，有 $x\cdot n=2/\sqrt2$，所以
$$
q=x-(x\cdot n)n=(1,1,-1).
$$
平移后的线上点可取 $x'=(1,3,0)$，新垂足为 $x'-(x'\cdot n)n=(1,3/2,-3/2)$。它和 $x'$ 之差是 $-\frac32(0,1,1)$，因此仍在线上。其第二、三分量之和为零，所以它与 $n$ 垂直。

</div>

<div data-mb-solution="olg01-line-moment-solution" data-mb-for="olg01-line-moment">

**1.2　用力矩还原直线。** 把 $x$ 改为 $x+tn$ 会多出 $tn\times n=0$，故 $m$ 与代表无关。取 $x=q$ 给出 $m=q\times n$。由三重积恒等式和 $q\cdot n=0$、$n\cdot n=1$，
$$
n\times m=n\times(q\times n)=q(n\cdot n)-n(n\cdot q)=q.
$$
平移后可用 $x+a$ 表示任意对应的线上点，力矩因此变成 $m+a\times n$。

</div>

<div data-mb-solution="olg01-spherical-coordinates-solution" data-mb-for="olg01-spherical-coordinates">

**1.3　球坐标中的一形式。** 直接求导得
$$
dn=e_\varphi\,d\varphi+\sin\varphi\,e_\psi\,d\psi.
$$
$e_\varphi,e_\psi$ 的范数均为一，且内积为零，故
$$
\theta=A\,d\varphi+B\sin\varphi\,d\psi,\qquad
\omega=d\varphi\wedge dA+\sin\varphi\,d\psi\wedge dB
       -B\cos\varphi\,d\varphi\wedge d\psi .
$$
最后一项来自 $d(\sin\varphi)=\cos\varphi\,d\varphi$。取 $p_1=A$、$p_2=B\sin\varphi$ 即回到正文的余切坐标式。

</div>

<div data-mb-solution="olg01-reverse-orientation-solution" data-mb-for="olg01-reverse-orientation">

**1.4　把箭头反向。** 垂足仍为 $q$，故 $J(n,q)=(-n,q)$，并且
$$
J^*\theta=q\cdot d(-n)=-\theta,\qquad J^*\omega=-\omega .
$$
记忘记方向的商投影为 $\pi_0$，则 $\pi_0\circ J=\pi_0$。若 $\omega=\pi_0^*\beta$，就会有 $J^*\omega=\pi_0^*\beta=\omega$，结合前式推出 $\omega=0$，与非退化矛盾。因此这一个二形式无法下降到无向直线空间。

</div>

<div data-mb-solution="olg01-homothety-solution" data-mb-for="olg01-homothety">

**1.5　从原点等比放大。** 因 $r>0$，方向不变，且垂足从 $q$ 变成 $rq$。记所得映射为 $D_r$，则 $D_r^*\theta=(rq)\cdot dn=r\theta$，从而 $D_r^*\omega=r\omega$。因为辛形式非零，所以恰在 $r=1$ 时保持它。

</div>

## 第二章　沿同一批法线恢复曲面

<div data-mb-solution="olg02-translated-sphere-solution" data-mb-for="olg02-translated-sphere">

**2.1　平移球面的法线。** $h=p\cdot n=a\cdot n+R$，因此 $q=a-(a\cdot n)n$。在直线族上，$\ell^*\theta=q\cdot dn=a\cdot dn=d(a\cdot n)$。原函数为 $a\cdot n+c$，恢复式给
$$
q+(a\cdot n+c)n=a+cn .
$$
故选 $c=R$ 恢复原球面和给定的外法向。

</div>

<div data-mb-solution="olg02-nonlagrangian-chart-solution" data-mb-for="olg02-nonlagrangian-chart">

**2.2　闭性会失败。** 所给映射是 $(u^1,u^2)\mapsto(u^1,u^2,0,u^1)$，投影回前两个坐标得到恒等，故它是浸入。代入第一章的典范一形式和辛形式，有
$$
\ell^*\theta=u^1\,du^2,\qquad \ell^*\omega=-du^1\wedge du^2 .
$$
该二形式处处非零。由命题 2.1，若有法向为 $n$、且每点落在对应线上的浸入曲面，所拉回的一形式必须恰当，进而闭。所以任何开的参数邻域上都不存在所求曲面。

</div>

<div data-mb-solution="olg02-cylinder-offset-solution" data-mb-for="olg02-cylinder-offset">

**2.3　圆柱的平行法面。** $p\cdot n=R$，所以 $q=(0,0,v)$。$dn$ 只有前两分量，故 $\ell^*\theta=q\cdot dn=0$。在连通参数片上任取常数 $h=c$，得到 $p_c(u,v)=(c\cos u,c\sin u,v)$。其两个偏导为 $c(-\sin u,\cos u,0)$ 和 $(0,0,1)$，当 $c\ne0$ 时独立，给出半径 $|c|$ 的圆柱片。取 $c=0$ 时，第一个偏导处处为零，像退化为柱轴。由于任何法面都必须满足 $dh=0$，这些取法已经穷尽该连通片上的局部选择。

</div>

<div data-mb-solution="olg02-period-obstruction-solution" data-mb-for="olg02-period-obstruction">

**2.4　沿赤道走一圈。** 去掉两极后可在每点附近写 $x=r\cos\psi,\ y=r\sin\psi$，其中 $r>0$，$\psi$ 为局部角度。代入得 $-y\,dx+x\,dy=r^2\,d\psi$，故 $\alpha=d\psi$ 在局部成立，因而 $\alpha$ 闭。将协向量 $\alpha_n$ 当作 $T_n^*S^2$ 中的点，得到一个光滑截面，其投影回球面是恒等，故对应的直线族为浸入。典范一形式在该截面上的拉回正是 $\alpha$，所以直线族为拉格朗日。

沿正向赤道 $(\cos t,\sin t,0)$（$0\le t\le2\pi$）积分，$\alpha$ 的拉回为 $dt$，积分等于 $2\pi$。若存在全局取点函数，$h=p\cdot n$ 必须满足 $dh=\alpha$，但全微分沿闭路的积分为零，矛盾。局部取一支角度时没有这一全局障碍，定理 2.2 给出局部正则法面。

</div>

<div data-mb-solution="olg02-regular-shifts-solution" data-mb-for="olg02-regular-shifts">

**2.5　给不同方向指定不同垂足。** $e_3-zn$ 与 $n$ 垂直，因此 $q(n)$ 是合法垂足。由 $n\cdot dn=0$，
$$
\ell^*\theta=2z\,e_3\cdot dn=2z\,dz=d(z^2).
$$
所以 $h=z^2+c$，给出 $p_c(n)=2z e_3+(c-z^2)n$。对切向量 $v\in T_nS^2$，记 $dz(v)=v\cdot e_3$。求导得
$$
dp_c(v)=2\,dz(v)(e_3-zn)+(c-z^2)v.
$$
它与 $v$ 的内积为 $2(dz(v))^2+(c-z^2)|v|^2$。若 $c>1$，则 $c-z^2>0$，对非零 $v$ 内积严格为正，故 $dp_c(v)\ne0$。若 $c=0$ 且 $n=(x,y,0)$ 在赤道上，取 $v=(-y,x,0)$。此时 $z=dz(v)=0$ 且 $v\ne0$，代入得 $dp_0(v)=0$。

</div>

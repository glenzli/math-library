# 习题解答

## 第一章

<div data-mb-solution="rigid-statics-01-move-origin-answer" data-mb-for="rigid-statics-01-move-origin">

**1.1** 相加得 $F=(4,-3)$。对原点的两项为 $1(-1)-2\cdot3=-7$ 与 $(-1)(-2)-1\cdot1=1$，合矩为 $-6$。对 $O'$，两个位置差是 $(-1,3)$ 与 $(-3,2)$，力矩分别为 $(-1)(-1)-3\cdot3=-8$、$(-3)(-2)-2\cdot1=4$，合矩 $-4$。换心项为 $(2,-1)\times(4,-3)=-2$，所以 $-6-(-2)=-4$。

</div>

<div data-mb-solution="rigid-statics-01-pair-answer" data-mb-for="rigid-statics-01-pair">

**1.2** 两力相消。对原点的力矩仅第一支力贡献，数值为 $\ell B$，并因零合力而不依参考点。所以当且仅当 $B=0$ 时等效于零；此时两个力的共同作用线是水平轴。把两个力同时反向，所得力矩为 $-\ell B$，合力仍为零。

</div>

<div data-mb-solution="rigid-statics-01-closest-answer" data-mb-for="rigid-statics-01-closest">

**1.3** 对 $(x,y)$ 的力矩是 $4x-3y$，故作用线为 $4x-3y=10$。其法向为 $(4,-3)$，最近点是原点沿单位法向前进 $10/5=2$，即 $(8/5,-6/5)$。也可将任意线上点写成此点加沿 $(3,4)$ 的向量；这两个向量垂直，长度平方的和在后一向量为零时最小。

</div>

<div data-mb-solution="rigid-statics-01-concurrent-answer" data-mb-for="rigid-statics-01-concurrent">

**1.4** 以 $C$ 为参考点，每个 $p_i-C$ 都与 $F_i$ 平行（零力项当然也贡献零），故 $M_C=0$。若 $F\ne0$，作用线条件为 $(p-C)\times F=0$，即 $p-C$ 与 $F$ 平行，直线过 $C$。若 $F=0$，刚体的合力与合矩同时为零，虚功率恒零，故等效于零。

</div>

<div data-mb-solution="rigid-statics-01-power-change-answer" data-mb-for="rigid-statics-01-power-change">

**1.5** 令 $a=O'-O$，在 $p=O'$ 处读得 $v'=v+\omega Ja$。代入得
$$
F\cdot v'+M_{O'}\omega
=F\cdot v+\omega(a\times F)+(M_O-a\times F)\omega
=F\cdot v+M_O\omega.
$$
换心改变了虚平移速度与合矩，两个变化在配对中抵消。

</div>

## 第二章

<div data-mb-solution="rigid-statics-02-pin-and-roller-answer" data-mb-for="rigid-statics-02-pin-and-roller">

**2.1** 已知力矩为 $1(-30)-1\cdot12+2=-40$ 牛顿·米。原点支承没有力矩，另一支承 $\lambda$ 的力矩为 $4\lambda$，故 $\lambda=10$ 牛顿。原点反力水平分量抵消 $12$ 牛顿，竖直分量加上 $10$ 牛顿须抵消 $-30$ 牛顿，故原点反力为 $(-12,20)$ 牛顿。$\lambda$ 为正，满足单边条件。

</div>

<div data-mb-solution="rigid-statics-02-couple-window-answer" data-mb-for="rigid-statics-02-couple-window">

**2.2** 以牛顿·米记录 $c$，$m_0=100-c$，中心 $a=2-c/50$。可行要求 $1\le 2-c/50\le4$，等价于 $-100\le c\le50$。当 $c=-100$ 时，$a=4$ 米，只能由右支点出 $50$ 牛顿；当 $c=50$ 时，$a=1$ 米，只能由左支点出 $50$ 牛顿。端点均允许接触反力为零。

</div>

<div data-mb-solution="rigid-statics-02-three-contacts-answer" data-mb-for="rigid-statics-02-three-contacts">

**2.3** 记最右反力为 $t$。矩方程要求中间的反力为 $30-3t$；总力方程给最左为 $2t$。于是构成且只构成 $(2t,30-3t,t)$ 牛顿，其中 $0\le t\le10$。当 $t=0$ 时，仅中间支点出力；当 $t>0$ 时左右支点同时为正，不能仅有一处出力。$t=10$ 时中间支点恰为零。

</div>

<div data-mb-solution="rigid-statics-02-horizontal-certificate-answer" data-mb-for="rigid-statics-02-horizontal-certificate">

**2.4** 取 $v=(1,0)$、$\omega=0$，即全体向右的纯平移速度。两支反力只能竖直，虚功率都是零，不论反力取正还是取负；外载荷在这个速度上的功率等于它的非零水平分量。总功率不能为零，故无解。

</div>

<div data-mb-solution="rigid-statics-02-same-abscissa-answer" data-mb-for="rigid-statics-02-same-abscissa">

**2.5** 竖直反力的总和必须是 $10$ 牛顿，两个接触无论怎样分配都给 $2\cdot10=20$ 牛顿·米的总力矩。故初始外矩可平衡，全部解为 $(s,10-s)$ 牛顿，$0\le s\le10$。外矩改为 $-15$ 牛顿·米后，力方程不变而所需反力矩变成 $15$ 牛顿·米，因而没有任何分配能满足。

</div>

## 第三章

<div data-mb-solution="rigid-statics-03-orientation-answer" data-mb-for="rigid-statics-03-orientation">

**3.1** 从第一端指向第二端的单位方向是 $(3/5,4/5)$，故第一端节点力为 $(6,8)$ 牛顿，第二端为 $(-6,-8)$ 牛顿。对原点，两个力矩分别为 $1\cdot8-0\cdot6=8$ 与 $4(-8)-4(-6)=-8$，总和为零。按受拉约定，第一端的力指向第二端，符号相符。

</div>

<div data-mb-solution="rigid-statics-03-rigid-motion-answer" data-mb-for="rigid-statics-03-rigid-motion">

**3.2** 位移速度差 $u_j-u_i=\omega J(p_j-p_i)$，垂直于边向量 $p_j-p_i$，所以沿杆方向 $d_{ij}$ 的投影为零。每一行都为零，得到 $Du=0$。这只是全体刚体虚运动对杆长的一阶性质；支承可另行截去其中一些运动，但不改变刚体运动在 $D$ 下为零的结论。

</div>

<div data-mb-solution="rigid-statics-03-collinear-answer" data-mb-for="rigid-statics-03-collinear">

**3.3** 取 $u_1=u_3=(0,0)$、$u_2=(0,1)$。三杆方向都是水平，故三个伸长速度均为零；两个支承的对应节点速度本来就是零，故 $B^{\mathsf T}u=0$。设节点 $2$ 的向下力大小为 $W>0$，则 $f^{\mathsf T}u=-W\ne0$，由定理 3.1 无解。未知数仍为三个轴力和三个支承分量，共六个；节点三个，每个给两个方程，也是六个。这一反例否定了单纯以数目判定可解的做法。

</div>

<div data-mb-solution="rigid-statics-03-self-stress-answer" data-mb-for="rigid-statics-03-self-stress">

**3.4** 取 $t_{12}=1$ 牛顿，另两杆力为零，在节点 $1$ 施 $-1$ 牛顿的水平反力，在节点 $2$ 施 $+1$ 牛顿的水平反力，两竖直反力均为零。对边 $12$，杆拉节点 $1$ 向右、拉节点 $2$ 向左，恰被上述反力抵消；节点 $3$ 无载。把这组齐次解乘上任意实数加到给定的一个解，仍满足双边支承下的全部节点方程，故反力不唯一。

</div>

<div data-mb-solution="rigid-statics-03-loaded-joints-answer" data-mb-for="rigid-statics-03-loaded-joints">

**3.5** 节点 $3$ 的水平、竖直平衡依次给
$$
\frac45t_{23}+4=0,\qquad -t_{13}-\frac35t_{23}-5=0,
$$
因此 $t_{23}=-5$、$t_{13}=-2$ 牛顿。节点 $2$ 的水平式为 $-t_{12}-\frac45t_{23}+2=0$，故 $t_{12}=6$ 牛顿；竖直式给 $r_2=3$ 牛顿。节点 $1$ 的反力为 $(-6,2)$ 牛顿。对原点，节点 $2$ 的水平外力矩为零，节点 $3$ 的外力矩为 $-3\cdot4=-12$ 牛顿·米，节点 $2$ 的反力矩为 $4\cdot3=12$ 牛顿·米；净力也因 $(-6,2)+(0,3)+(4,-5)+(2,0)=0$ 而平衡。

</div>

# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**解答 1.1。** 由极化公式，$B_q((x,y),(s,t))=xt+ys$。取 $u=(1,1/2)$ 与 $v=(1,-1/2)$，坐标矩阵行列式为 $-1$，故它们构成基。$q(u)=1$、$q(v)=-1$ 且 $B_q(u,v)=-1/2+1/2=0$，所以这是所需的对角基。对 $q_0$，有 $B_{q_0}((x,y),(s,t))=xs$，因此 $B_{q_0}((0,1),(s,t))=0$ 对所有 $(s,t)$ 成立。找不到与 $(0,1)$ 配对为 $1$ 的向量，命题 1.2 在这里无法应用。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**解答 1.2。** 对 $v=(1,1,1)$，有 $q(v)=1+2-3=0$。取 $w=(1,0,0)$，则 $B_q(v,w)=1$ 且 $q(w)=1$，故 $w'=w-v/2=(1/2,-1/2,-1/2)$ 与 $v$ 生成一个双曲平面。取 $u=(0,3,2)$，算得 $B_q(v,u)=6-6=0$，$B_q(w',u)=-3+3=0$。由引理 1.1，余空间是一维，故 $u$ 生成余线。$q(u)=2\cdot9-3\cdot4=6$，所以 $q\cong H\perp\langle6\rangle$。有理数域上的非退化一维型各向异性，定理 1.5 给出指数 $1$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**解答 1.3。** 第一种令 $v=e_1$、$w=e_2$。$z=v-w$ 满足 $q(z)=2$，且 $B_q(v,z)=1$，所以 $R_z(v)=v-z=w$。

第二种令 $v=e_1$、$w=(1,1,1)$。$q(v-w)=0$，而 $z=v+w=(2,1,1)$ 满足 $q(z)=4$，$B_q(v,z)=2$。故 $R_z(v)=v-z=-w$。由于 $q(w)=1$ 且 $B_q(-w,w)=-1$，有 $R_w(-w)=-w+2w=w$，于是 $R_w\circ R_z$ 完成对齐。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**解答 1.4。** 用 $e_i$ 表示坐标基向量。$u=e_1+e_2$、$v=e_3+e_4$ 取值为零，且 $B_q(u,v)=0$，所以 $\operatorname{span}(u,v)$ 是二维全迷向子空间。给定型本身就是 $H^2$，由定理 1.5，任意全迷向子空间维数至多为 $2$。另一方面，$e_1+e_2$ 和 $e_1-e_2$ 线性无关，各自取值为零，但它们的和为 $2e_1$，取值为 $4\ne0$。它们的张成空间并非全迷向。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**解答 1.5。** 取维数得 $\dim V+2s=2t$，所以 $t\ge s$。右侧可写成 $H^s\perp H^{t-s}$。按定理 1.4 消去 $H^s$，即得 $V\cong H^{t-s}$。$V$ 为零恰当 $t=s$，此时原等距也确实成立。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**解答 2.1。** $q$ 有两个正系数和一个负系数，签名为 $1$。$r$ 有一正一负，签名为 $0$。在实数域分别以 $1/2$、$1/3$ 缩放 $q$ 的头两个坐标基向量，得到 $\langle1,-1,1\rangle$。用 $1/2$ 缩放 $r$ 的第二个基向量，得到 $\langle1,-1\rangle$。重排得 $q\perp r\cong H^2\perp\langle1\rangle$，所以双曲平面个数为 $2$，各向异性核为 $\langle1\rangle$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**解答 2.2。** 直和的 Gram 矩阵是分块对角矩阵，故 $D(q\perp r)=D(q)D(r)$。符号指数满足
$$
\frac{(m+n)(m+n-1)}2=\frac{m(m-1)}2+\frac{n(n-1)}2+mn.
$$
代入定义便得所求公式。若 $q=r=\langle1\rangle$，各自的 $\Delta$ 是 $\overline{1}$，而 $\Delta(\langle1,1\rangle)=\overline{-1}$。$-1$ 在实数域中无平方根，故两平方类不同。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**解答 2.3。** 两个型的行列式分别为 $1,4$，同属一个平方类。$\langle1,1\rangle$ 在 $(1,1)$ 处取值 $2$，$\langle2,2\rangle$ 在 $(1,0)$ 处取值 $2$。故定理 2.3 给出等距。对 $\langle1,1\rangle$ 取新基 $(1,1),(1,-1)$，两向量的配对值为 $1-1=0$，取值都是 $2$，基矩阵行列式为 $-2\ne0$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**解答 2.4。** 两型的实签名都是 $2$，行列式是 $7,63$，后者是前者的 $9$ 倍，故有符号判别式均为 $\overline{-7}$。$\langle3,21\rangle$ 在 $(1,0)$ 处取值 $3$。如果 $\langle1,7\rangle$ 也表示 $3$，清分母后得到一个公因数为 $1$ 的整数三元组 $x,y,z$，其中 $z\ne0$，满足 $x^2+7y^2=3z^2$。模 $7$ 的平方剩余为 $0,1,2,4$。若 $7\nmid z$，右侧模 $7$ 在 $3,6,5$ 中，均非平方剩余。因此 $7\mid z$，也有 $7\mid x$。再代回得 $49\mid7y^2$，故 $7\mid y$，矛盾。因此两型不等距。它们在有理数上皆正定而各向异性，命题 2.1 给出不同的 Witt 类。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**解答 2.5。** $d>0$ 时实签名为 $0$，故扩域后为零类。若 $d=a^2$ 且 $a\in\mathbb Q^\times$，则在有理数上 $(a,1)$ 取值为零。二元型非退化，命题 1.2 使它等距于 $H$，故类为零。若 $d$ 不是有理平方，任何有理零值向量 $(x,y)$ 若满足 $y\ne0$，便给出 $d=(x/y)^2$，矛盾。若 $y=0$，则 $x^2=0$，故向量为零。这个型因此各向异性，其维数为 $2$，由命题 2.1 知它的类非零。取 $d=2$ 即得到核中的非零元素。事实上若 $2=a^2/b^2$，其中 $a,b$ 为互素整数且 $b\ne0$，则 $a^2=2b^2$ 使 $a$ 为偶数，代回又使 $b$ 为偶数，矛盾。

</div>

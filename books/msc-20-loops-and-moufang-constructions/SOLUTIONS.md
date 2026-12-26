# 习题解答

## 第一章

<div data-mb-solution="answer-loop-01-affine-divisions" data-mb-for="loop-01-affine-divisions">

**1.1。** 在 $\mathbb Z/5\mathbb Z$ 中 $2$ 的逆是 $3$，$3$ 的逆是 $2$。分别解 $2x+3z+1=y$ 和 $2z+3y+1=x$，得

$$
x\backslash y=2(y-2x-1),\qquad x/y=3(x-3y-1).
$$

一个左单位元 $e$ 须使 $2e+3x+1=x$ 对任意 $x$ 成立，在 $x=0,1$ 处相减会要求 $3=1$。一个右单位元须使 $2x+3e+1=x$ 恒成立，类似会要求 $2=1$，故两种单侧单位元都不存在。取 $a=1,b=2$ 时，$R_2(x)=2x+2$，$L_1(y)=3y+3$，所求运算为

$$
x\circ y=2\bigl(3(x-2)\bigr)+3\bigl(2(y-3)\bigr)+1=x+y-4 .
$$

单位元为 $4=1*2$，与该公式直接给出的结果一致。

</div>

<div data-mb-solution="answer-loop-01-finite-cancellation" data-mb-for="loop-01-finite-cancellation">

**1.2。** 左消去律保证每个 $L_a$ 为单射，右消去律保证每个 $R_a$ 为单射。有限集合上的自单射也是满射，所以它们都是双射。$(\mathbb N_0,+)$ 两侧都能消去，却无法在集合内解 $2+x=1$，平移 $L_2$ 因而不是满射。无限集合上的自单射不自动满射。

</div>

<div data-mb-solution="answer-loop-01-homomorphisms" data-mb-for="loop-01-homomorphisms">

**1.3。** 设源和目标单位元分别为 $e,e'$。由 $\phi(e)\phi(e)=\phi(e)=\phi(e)e'$，消去左因子 $\phi(e)$，得到 $\phi(e)=e'$。把 $\phi$ 应用到 $a(a\backslash b)=b$ 与 $(b/a)a=b$，由目标方程的唯一解得到

$$
\phi(a\backslash b)=\phi(a)\backslash\phi(b),\qquad
\phi(b/a)=\phi(b)/\phi(a).
$$

若 $a$ 在左结合核中，则对任意目标中的 $x',y'$，由满射性取 $x,y$ 使 $x'=\phi(x),y'=\phi(y)$。对 $(ax)y=a(xy)$ 应用 $\phi$，就得到 $(\phi(a)x')y'=\phi(a)(x'y')$。把原式中固定的 $a$ 分别放在中间和最后，同样得到中、右结合核的断言。若 $a$ 还与源中每个元素交换，将 $ax=xa$ 应用 $\phi$ 并令 $\phi(x)$ 遍历目标，便知 $\phi(a)$ 在目标中心。

</div>

<div data-mb-solution="answer-loop-01-product-nuclei" data-mb-for="loop-01-product-nuclei">

**1.4。** 直积的单位元是两个单位元组成的有序对，左右除法就是分别求两个坐标的解，所以它是幺拟群。对三个位置 $j=\ell,m,r$，都有

$$
N_j(P\times Q)=N_j(P)\times N_j(Q).
$$

若两个分量各自满足某一个位置的重结合等式，则逐坐标可知有序对满足等式。反过来，若有序对满足等式，令另两个输入在 $P$ 坐标任取、$Q$ 坐标均为单位元，即得第一分量的对应条件，交换两因子得到另一个分量的条件。逐坐标的交换关系也能这样检验。对三个结合核取交并加上交换条件即得 $Z(P\times Q)=Z(P)\times Z(Q)$。

</div>

<div data-mb-solution="answer-loop-01-isotopy-to-group" data-mb-for="loop-01-isotopy-to-group">

**1.5。** 设 $a=\alpha(e),b=\beta(e)$。代入 $x=e$ 或 $y=e$，分别给出 $\gamma(y)=a\beta(y)$、$\gamma(x)=\alpha(x)b$，且 $\gamma(e)=ab$。于是在群 $G$ 里

$$
\gamma(xy)=\gamma(x)b^{-1}a^{-1}\gamma(y)
=\gamma(x)\gamma(e)^{-1}\gamma(y).
$$

令 $\psi(x)=\gamma(e)^{-1}\gamma(x)$，便有 $\psi(xy)=\psi(x)\psi(y)$。$\psi$ 是双射，因为 $\gamma$ 是双射而左乘常元可逆。这个同构使 $Q$ 的任一三元乘积两种括号在 $G$ 中相等，再由单射推出 $Q$ 中也相等。

</div>

## 第二章

<div data-mb-solution="answer-loop-02-cyclic-extension" data-mb-for="loop-02-cyclic-extension">

**2.1。** 因 $f(x,y)=xy$ 双线性，

$$
f(x,y)+f(x+y,z)=xy+xz+yz=f(y,z)+f(x,y+z).
$$

所以 $D_f=0$，$Q_f$ 是群。令 $p=(0,1)$，则 $p^2=(1,0)$、$p^3=(1,1)$、$p^4=(0,0)$，故这个四元素群由 $p$ 生成。若存在保乘法的截面，$1\in B$ 的像必须在 $(0,1)$ 或 $(1,1)$ 之中，两者的平方都是 $(1,0)\ne(0,0)$。保乘法的截面须把 $1+1=0$ 送到单位元，矛盾。

</div>

<div data-mb-solution="answer-loop-02-bilinear-extension" data-mb-for="loop-02-bilinear-extension">

**2.2。** $f$ 双线性，所以 $f(x+y,z)=f(x,z)+f(y,z)$、$f(x,y+z)=f(x,y)+f(x,z)$，代入得 $D_f=0$。$u*v=(1,e_1+e_2)$，$v*u=(0,e_1+e_2)$。$f(e_i,e_i)=0$，故 $u,v$ 都是自己的逆。再算 $(u*v)*u=(1,e_2)$，因为 $f(e_1+e_2,e_1)=0$，最后 $(1,e_2)*v=(1,0)$。所以交换子是非平凡的中心元 $(1,0)$。

</div>

<div data-mb-solution="answer-loop-02-eight-element-nuclei" data-mb-for="loop-02-eight-element-nuclei">

**2.3。** $D_f(x,y,z)=x_1(y_1z_2+z_1y_2)$。对左结合核固定 $x$。若 $x_1=0$，该式对所有 $y,z$ 都为零，若 $x_1=1$，取 $y=e_1,z=e_2$ 则等于 $1$。故左结合核是所有 $(a,x)$ 满足 $x_1=0$ 的元素。

对中结合核固定 $y$。取 $x=e_1$ 后分别代入 $z=e_1,e_2$，读出 $y_2$ 与 $y_1$，故条件等价于 $y=0$。对右结合核固定 $z$ 同理，取 $x=e_1$ 后令 $y=e_1,e_2$ 读出 $z_2$ 与 $z_1$，故条件等价于 $z=0$。所以中、右结合核都等于 $A\times\{0\}$。三个结合核的交也等于它，而命题 2.1 说明其全部元素都在中心。于是中心恰等于 $A\times\{0\}$。

</div>

<div data-mb-solution="answer-loop-02-change-section" data-mb-for="loop-02-change-section">

**2.4。** 在模 $3$ 下

$$
f'(1,1)=b(1)+b(1)-b(2)=2,\qquad
f'(1,2)=b(1)+b(2)-b(0)=1.
$$

同构 $Q_{f'}\to A\times B$ 取 $\Phi(a,x)=(a+b(x),x)$。$\Phi$ 可逆，且将 $(a,x)*(c,y)$ 映到 $(a+c+f'(x,y)+b(x+y),x+y)=(a+c+b(x)+b(y),x+y)$，恰等于两个像在直积群中的和。

</div>

<div data-mb-solution="answer-loop-02-splitting-test" data-mb-for="loop-02-splitting-test">

**2.5。** 截面必写成 $s(x)=(b(x),x)$。若它保乘法，由单位元的唯一性或题 1.3 得 $s(0)=(0,0)$，所以 $b(0)=0$。保乘法条件是

$$
b(x)+b(y)+f(x,y)=b(x+y),
$$

恰为 $f+\partial b=0$。反过来，若有 $b(0)=0$ 满足这式，按同一公式给出的 $s$ 就是保乘法截面。命题 2.5 此时给出同构 $Q_f\to A\times B$，$(a,x)\mapsto(a-b(x),x)$。它把每个 $(a,0)$ 固定，第二坐标也保持不变，故两端标记都被固定。

</div>

## 第三章

<div data-mb-solution="answer-loop-03-small-chein" data-mb-for="loop-03-small-chein">

**3.1。** 这里 $g^{-1}=g,h^{-1}=h$，而 $gh=(123),hg=(132)$。因此

$$
(u\cdot g)\cdot h=(g^{-1}h^{-1})u=(123)u,\qquad
u\cdot(g\cdot h)=(h^{-1}g^{-1})u=(132)u .
$$

对两标记因子要交换群坐标的次序并取第二个输入的逆。所以 $(gu)\cdot(hu)=h^{-1}g=(132)$，而 $(hu)\cdot(gu)=g^{-1}h=(123)$。

</div>

<div data-mb-solution="answer-loop-03-dihedral-action" data-mb-for="loop-03-dihedral-action">

**3.2。** 令 $\Phi(a,\epsilon)(t)=(-1)^\epsilon t+a$，则

$$
(\Phi(a,\epsilon)\circ\Phi(b,\eta))(t)
=(-1)^{\epsilon+\eta}t+a+(-1)^\epsilon b .
$$

这正是定理 3.2 中阿贝尔群情形的乘法。因此 $\Phi$ 是到这些置换的满同态，其像本身是群。由 $t=0$ 的取值可恢复 $a$，由 $t=1$ 与 $t=0$ 的取值之差可恢复 $(-1)^\epsilon$，而 $1\ne -1$ 在模 $5$ 下成立。所以映射单射，给出所求同构。

</div>

<div data-mb-solution="answer-loop-03-chein-center" data-mb-for="loop-03-chein-center">

**3.3。** 若 $gu$ 与所有未标记的 $h$ 交换，则 $(gh^{-1})u=(gh)u$，从而每个 $h$ 都满足 $h=h^{-1}$。但在这样的群里，$hk=(hk)^{-1}=k^{-1}h^{-1}=kh$ 对所有 $h,k$ 成立，与 $G$ 非阿贝尔矛盾。因此中心元素全都未标记。若 $z\in G$ 在 $M(G,2)$ 的中心，则它先须在 $Z(G)$，而与 $u$ 交换要求 $zu=z^{-1}u$，即 $z^2=e$。

反过来，设 $z\in Z(G)$ 且 $z=z^{-1}$。令 $T_z(g_\epsilon)=(zg)_\epsilon$，其中 $g_0=g,g_1=gu$。按四槽乘法，$z$ 从左、右乘任一元素都给出 $T_z$。同时，对于任意 $p,q$，把任一个输入的群坐标乘 $z$ 都会将结果的群坐标乘 $z$。因为群坐标表达式只把各输入照原样或取逆使用一次，且 $z$ 与群中所有元素交换、取逆不变。故 $T_z(p)q=T_z(pq)=pT_z(q)$。这给出 $z$ 分别处在三个位置时的重结合关系，故 $z$ 属于中心。结论为

$$
Z(M(G,2))=\{z\in Z(G):z^2=e\}.
$$

$S_3$ 的中心只有 $e$。例如一个中心置换必须同时与 $(12)$、$(23)$ 交换，由共轭换位的公式知它保持 $\{1,2\}$、$\{2,3\}$ 各为集合，因此固定 $2$，也固定 $1,3$。故 $M(S_3,2)$ 的中心也只有 $e$。

</div>

<div data-mb-solution="answer-loop-03-generated-dihedral" data-mb-for="loop-03-generated-dihedral">

**3.4。** 置 $H=\langle g\rangle$。定义 $\Psi:M(H,2)\to M(G,2)$，令 $\Psi(a)=a,\ \Psi(au)=(ha)u$。它是单射。对 $a,b\in H$，未标记的积照常，而另外三种乘积分量分别为

$$
a\cdot((hb)u)=(hba)u,\quad
((ha)u)\cdot b=(hab^{-1})u,\quad
((ha)u)\cdot((hb)u)=(hb)^{-1}(ha)=b^{-1}a .
$$

与 $M(H,2)$ 的对应乘积经过 $\Psi$ 后完全一致。于是 $\Psi$ 的像是子幺拟群，含 $g$ 和 $hu$。反过来，生成子幺拟群含所有 $g$ 的整数幂 $a$，又含 $a\cdot(hu)=(ha)u$，所以等于像 $H\cup\{(ha)u:a\in H\}$。若 $g$ 有阶 $3$，像有六个元素。它由阿贝尔群 $H$ 按反演半直积得到，故运算结合。

</div>

<div data-mb-solution="answer-loop-03-first-identity-fails" data-mb-for="loop-03-first-identity-fails">

**3.5。** 写 $d=e_1+e_2$。坐标公式给出 $xy=(0,0)$、$zx=(0,d)$、$yz=(0,d)$，因为相应补偿项都为零。因此 $(xy)(zx)=(0,d)$。另一方面 $f(e_1,d)=1$，故 $x(yz)=(1,e_2)$，而 $f(e_2,e_1)=0$，所以 $(x(yz))x=(1,d)$。这两边相差非零的中心坐标 $(1,0)$，显示这个中心扩张中的中间 Moufang 恒等式失效。

</div>

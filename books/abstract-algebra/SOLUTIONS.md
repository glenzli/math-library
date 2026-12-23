# 习题解答

## 第一章

<div data-mb-solution="groups-permutation-generators-answer" data-mb-for="groups-permutation-generators">

**解答 1.1.** 计算 $sc$ 时，$1$ 先到 $2$ 再到 $1$，$2$ 到 $3$，$3$ 到 $2$，所以 $sc=(2\,3)$。计算 $cs$ 时，$1$ 到 $3$，$2$ 回到 $2$，$3$ 到 $1$，所以 $cs=(1\,3)$。由 $c$ 本身生成的子群有 $e,c,c^2$ 三个元素。$s$ 有阶 $2$，而该子群的两个非单位元都有阶 $3$，所以 $s$ 不在其中。三项 $s,sc,sc^2$ 两两不同，由左消去可知。它们同 $e,c,c^2$ 也无重合，否则右乘相应的 $c$ 的逆幂就能推出 $s\in\langle c\rangle$。这六个元素都在 $\langle\{s,c\}\rangle$ 中，而三元集合的置换恰有 $3\cdot2\cdot1=6$ 个，故等式成立。

</div>

<div data-mb-solution="groups-integer-generators-answer" data-mb-for="groups-integer-generators">

**解答 1.2.** 所有由 $18,30$ 作出的整数线性组合都在 $6\mathbb Z$ 中，因为两项都被 $6$ 整除。另一方面，$2\cdot18-30=6$ 在生成的子群中，反复相加与取负可得任意 $6$ 的倍数。因此 $\langle\{18,30\}\rangle=6\mathbb Z$。

</div>

<div data-mb-solution="groups-integer-homomorphisms-answer" data-mb-for="groups-integer-homomorphisms">

**解答 1.3.** 令 $a=f(1)$，由加法群中的整数幂公式 $f(n)=na$。反过来，每个整数 $a$ 都给出同态 $n\mapsto na$。其像为 $a\mathbb Z$，且 $a=0$ 时核为全体整数，$a\ne0$ 时核只有 $0$。因此单射恰在 $a\ne0$ 时成立，满射恰在 $a=1$ 或 $a=-1$ 时成立。

</div>

<div data-mb-solution="groups-subgroup-union-answer" data-mb-for="groups-subgroup-union">

**解答 1.4.** 若一个子群包含另一个，并集就是较大的子群。反过来，假设两边都没有包含关系，取 $h\in H\setminus K$ 与 $k\in K\setminus H$。若 $hk\in H$，左乘 $h^{-1}$ 得 $k\in H$，矛盾。若 $hk\in K$，右乘 $k^{-1}$ 得 $h\in K$，也矛盾。所以 $hk$ 不在并中，并集无法对乘法封闭。

</div>

## 第二章

<div data-mb-solution="quotient-index-two-answer" data-mb-for="quotient-index-two">

**解答 2.1.** 当 $g\in H$ 时 $gH=H=Hg$。若 $g\notin H$，因为有两个左陪集，$gH$ 是 $H$ 的补集。取逆给出左右陪集的双射，故右陪集也有两个，$Hg$ 同样是 $H$ 的补集。因此 $gH=Hg$，$H$ 正规。令 $a=gH$ 是另一陪集。$H$ 是单位元，且 $a^{-1}$ 是与 $H$ 不同的元素，所以只能是 $a$。因此 $a^2=H$，商群与 $\mathbb Z/2\mathbb Z$ 同构。

</div>

<div data-mb-solution="quotient-modular-map-answer" data-mb-for="quotient-modular-map">

**解答 2.2.** 若规则良定义，$[0]_m=[m]_m$ 在目标中也必须同值，所以 $n\mid m$。若 $n\mid m$，两个整数同余模 $m$ 必然同余模 $n$，故规则良定义且保持加法。每个 $[b]_n$ 都是 $[b]_m$ 的像，因而像为整个 $\mathbb Z/n\mathbb Z$。核为所有 $[a]_m$ 中 $n\mid a$ 的类，即由 $[n]_m$ 生成的子群，含 $m/n$ 个元素。

</div>

<div data-mb-solution="quotient-intersection-example-answer" data-mb-for="quotient-intersection-example">

**解答 2.3.** $4$ 和 $6$ 的整数线性组合都是偶数，而 $6-4=2$，所以 $H+N=2\mathbb Z$。同时被 $4$ 和 $6$ 整除的整数是 $12$ 的倍数，因此 $H\cap N=12\mathbb Z$。定理 2.6 在这里给出

$$
4\mathbb Z/12\mathbb Z\longrightarrow 2\mathbb Z/6\mathbb Z,\qquad
4k+12\mathbb Z\longmapsto 4k+6\mathbb Z.
$$

源中的三个陪集代表 $0,4,8$ 分别送到目标中用 $0,4,2$ 代表的陪集。

</div>

<div data-mb-solution="quotient-internal-product-answer" data-mb-for="quotient-internal-product">

**解答 2.4.** 对 $h\in H,n\in N$，交换子 $hnh^{-1}n^{-1}$ 属于 $N$，因为 $hnh^{-1}\in N$，也属于 $H$，因为 $nh^{-1}n^{-1}\in H$。交只有 $e$，所以 $hn=nh$。这使乘法映射 $H\times N\to G$ 成为同态，且 $HN=G$ 保证满射。若 $hn=e$，则 $h=n^{-1}\in H\cap N=\{e\}$，因而 $h=n=e$。核平凡使映射单射，故它是同构。

</div>

## 第三章

<div data-mb-solution="actions-cube-answer" data-mb-for="actions-cube">

**解答 3.1.** 任意二元子集都可由置换送达，故轨道大小为 $\binom42=6$。稳定的置换分别排列 $\{1,2\}$ 与 $\{3,4\}$，共 $2\cdot2=4$ 个。也可由 $24/6=4$ 得到。

</div>

<div data-mb-solution="actions-sylow-twenty-answer" data-mb-for="actions-sylow-twenty">

**解答 3.2.** Sylow $5$-子群数整除 $4$ 且模 $5$ 余 $1$，因此只有一个。共轭将它送到自身，故正规。任一非单位元的阶整除 $5$ 且大于一，故它生成整个子群。

</div>

<div data-mb-solution="actions-order-square-answer" data-mb-for="actions-order-square">

**解答 3.3.** 非平凡中心的阶只能为 $p$ 或 $p^2$。若中心为全群即成立；否则 $G/Z(G)$ 有素数阶，因而循环。设 $gZ(G)$ 生成它，则全群任意两个元素可写成 $g^i z$ 与 $g^j w$，中心元素与一切因子交换，故两元素可交换。

</div>

## 第四章

<div data-mb-solution="free-cyclic-presentation-answer" data-mb-for="free-cyclic-presentation">

**解答 4.1.** 任意字是 $t^k$，按模 $m$ 归约后至多有 $m$ 个候选。令 $t$ 映至加法群 $\mathbb Z/m\mathbb Z$ 的 $[1]$，关系成立，产生满同态。目标恰有 $m$ 点，故这些代表全相异。

</div>

<div data-mb-solution="free-abelianization-answer" data-mb-for="free-abelianization">

**解答 4.2.** 将字母分别送到 $(1,0),(0,1)$，得到到 $\mathbb Z^2$ 的同态并经过阿贝尔化。反向送 $(m,n)$ 到阿贝尔化中的 $a^mb^n$，由交换性为同态。两个方向的复合固定各自生成元，故为恒等。

</div>

<div data-mb-solution="free-nonsplit-cyclic-answer" data-mb-for="free-nonsplit-cyclic">

**解答 4.3.** 若存在同态截面，则 $[1]_2$ 的像必须约化为 $[1]_2$，所以是 $[1]_4$ 或 $[3]_4$。这两者都为四阶，同态却要把二阶元素送到阶整除二的元素，矛盾。

</div>

## 第五章

<div data-mb-solution="rings-upper-triangular-answer" data-mb-for="rings-upper-triangular">

**解答 5.1.** 上三角乘法的对角元分别是两因子对应对角元的积，相加也逐坐标。单位矩阵映到 $(1,1)$，而每对元素可由对角矩阵给出。核为两对角元均为零的上三角矩阵，商由第一同构定理为 $k\times k$。

</div>

<div data-mb-solution="rings-crt-three-answer" data-mb-for="rings-crt-three">

**解答 5.2.** 可取三份系数 $15,10,6$，分别在目标坐标模 $2,3,5$ 取 $1$，其余坐标取零。于是 $15+20+18=53$，给出 $[23]_{30}$。CRT 及 $(2)\cap(3)\cap(5)=(30)$ 说明类唯一。

</div>

<div data-mb-solution="rings-prime-quotient-answer" data-mb-for="rings-prime-quotient">

**解答 5.3.** 因为 $2\cdot3\in(6)$ 而 $2,3$ 分别不在其中，$(6)$ 不素。极大理想一定素，故它也不极大；也可用 $(6)\subsetneq(2)\subsetneq\mathbb Z$ 直接验证。

</div>

## 第六章

<div data-mb-solution="factor-polynomial-gcd-answer" data-mb-for="factor-polynomial-gcd">

**解答 6.1.** 相减得 $(t^3-1)-t(t^2-1)=t-1$。两多项式都被 $t-1$ 整除，任何公因子又整除此线性组合，故最大公因子为 $t-1$。

</div>

<div data-mb-solution="factor-shift-eisenstein-answer" data-mb-for="factor-shift-eisenstein">

**解答 6.2.** 平移是 $\mathbb Q[t]$ 的自同构，逆为 $t\mapsto t-1$，保持不可约性。平移后得到 $t^4+5t^3+10t^2+10t+5$，对素元 $5$ 满足 Eisenstein 条件。

</div>

<div data-mb-solution="factor-content-scaling-answer" data-mb-for="factor-content-scaling">

**解答 6.3.** 写 $u=a/b$ 且整数 $a,b$ 互素，$bf=ag$。若某素数整除 $b$，则整除 $g$ 的所有系数，矛盾，所以 $b$ 为单位。若某素数整除 $a$，则整除 $f$ 的所有系数，亦矛盾。故 $a,b$ 都是单位。

</div>

## 第七章

<div data-mb-solution="field-quadratic-inverse-answer" data-mb-for="field-quadratic-inverse">

**解答 7.1.** 乘以共轭有 $(3+2\sqrt2)(3-2\sqrt2)=9-8=1$。一般的乘积为 $a^2-2b^2$。它为零时，若 $b\ne0$ 会推出 $\sqrt2$ 为有理数；若 $b=0$ 则 $a=0$。对非零元，除以这个非零有理数即可。

</div>

<div data-mb-solution="field-present-four-answer" data-mb-for="field-present-four">

**解答 7.2.** $t^2+t+1$ 在 $\mathbb F_2$ 中没有根，故不可约。令 $a$ 为其商域中的 $[t]$。四个元素为 $0,1,a,a+1$，且 $a^2=a+1$，$(a+1)^2=a$。因此 Frobenius 固定 $0,1$，交换 $a,a+1$。

</div>

<div data-mb-solution="field-extension-degree-answer" data-mb-for="field-extension-degree">

**解答 7.3.** $t^3-2$ 由第 6 章的 Eisenstein 判据不可约，所以次数为 $3$，基为 $1,\alpha,\alpha^2$。由 $\alpha^3=2$，逆元为 $\alpha^2/2$。

</div>

## 第八章

<div data-mb-solution="galois-finite-field-answer" data-mb-for="galois-finite-field">

**解答 8.1.** $\mathbb F_{p^r}$ 是 $t^{p^r}-t$ 的可分分裂域，对应群有 $r$ 个元素。Frobenius 阶也为 $r$，故生成这个群。对每个 $d\mid r$，唯一的指数 $d$ 子群由 Frobenius 的 $d$ 次幂生成，固定域对 $\mathbb F_p$ 的次数为 $d$，恰含 $p^d$ 个元素。

</div>

<div data-mb-solution="galois-primitive-example-answer" data-mb-for="galois-primitive-example">

**解答 8.2.** 令 $s=\sqrt2+\sqrt3$。有 $s^{-1}=\sqrt3-\sqrt2$，故 $(s-s^{-1})/2=\sqrt2$、$(s+s^{-1})/2=\sqrt3$。于是两域相同且次数为四。$s^2=5+2\sqrt6$，写成 $(s^2-5)^2=24$ 得 $s^4-10s^2+1=0$。该首一多项式次数四，所以就是最小多项式。

</div>

<div data-mb-solution="galois-nonnormal-cubic-answer" data-mb-for="galois-nonnormal-cubic">

**解答 8.3.** 该域包含在实数里，而另外两个根为非实数。任意自同构都把 $\alpha$ 送到同一个域中的根，只有 $\alpha$ 可选；该根生成整个域，故只有恒等自同构。

</div>

<div data-mb-solution="galois-inseparable-no-primitive-answer" data-mb-for="galois-inseparable-no-primitive">

**解答 8.4.** 因 $s,t$ 各自满足次数 $p$ 的方程，$[L:K]\le p^2$。考察 $s^it^j$，其中 $0\le i,j<p$。若它们在 $K$ 上有线性关系，清除所有分母后，每个系数可写为 $s^p,t^p$ 的多项式。把等式展开，各项中的 $s,t$ 指数模 $p$ 分别为 $i,j$，所以不同的 $(i,j)$ 不会产生同一个单项式。由 $s,t$ 独立，各系数多项式均为零。这给出 $p^2$ 个线性无关元，故次数为 $p^2$。对任意有理函数 $z(s,t)$ 取 $p$ 次幂，将分子分母逐项取幂后只含 $s^p,t^p$，所以 $z^p\in K$。于是 $z$ 在 $K$ 上满足次数 $p$ 的方程，不能单独生成次数 $p^2$ 的扩张。

</div>

## 第九章

<div data-mb-solution="module-free-cyclic-answer" data-mb-for="module-free-cyclic">

**解答 9.1.** 第二条关系使 $e_2=-e_1$，所以由 $e_1$ 生成且阶整除二。将 $e_1,e_2$ 都送到 $[1]\in\mathbb Z/2$ 给出满同态，故群恰为 $\mathbb Z/2$。

</div>

<div data-mb-solution="module-infinite-sums-answer" data-mb-for="module-infinite-sums">

**解答 9.2.** 每个直和元素只有有限个非零坐标，所以取总和有定义且可加。积中的常值 $1$ 序列有无限个非零坐标，其有限部分和趋于无穷，公式所需的有限和不存在。

</div>

<div data-mb-solution="module-split-example-answer" data-mb-for="module-split-example">

**解答 9.3.** 第一包含的像恰为第二投影的核，包含单射、投影满射。第二因子的包含复合第二投影为 $1_N$，故给出截面。

</div>

## 第十章

<div data-mb-solution="smith-integer-matrix-answer" data-mb-for="smith-integer-matrix">

**解答 10.1.** 矩阵的所有元素的最大公因子为 $2$，行列式为 $12$，故两个非零对角项为 $2,6$。余核为 $\mathbb Z/2\oplus\mathbb Z/6$。

</div>

<div data-mb-solution="smith-cyclic-pair-answer" data-mb-for="smith-cyclic-pair">

**解答 10.2.** 用对角矩阵 $\operatorname{diag}(18,30)$ 呈示。一阶子式生成 $(6)$，二阶子式生成 $(540)$，所以 Smith 因子为 $6,90$，所求同构类型为 $\mathbb Z/6\oplus\mathbb Z/90$。

</div>

<div data-mb-solution="smith-single-relation-answer" data-mb-for="smith-single-relation">

**解答 10.3.** 呈示矩阵只有一列，所有一阶子式的最大公因子为 $2$，故唯一非零 Smith 因子为 $2$。余核为 $\mathbb Z^2\oplus\mathbb Z/2$。

</div>

## 第十一章

<div data-mb-solution="tensor-quotient-ideal-answer" data-mb-for="tensor-quotient-ideal">

**解答 11.1.** 把 $[r]\otimes n$ 送到 $[rn]$，更换 $r$ 的代表只改一个 $IN$ 的元素，且配对平衡。反向把 $n$ 送到 $[1]\otimes n$，它消去 $in$，因为 $[1]\otimes in=[i]\otimes n=0$。于是反向下降到 $N/IN$。在纯张量及任意模类上检查，复合为恒等。

</div>

<div data-mb-solution="tensor-integer-computation-answer" data-mb-for="tensor-integer-computation">

**解答 11.2.** 分别由最大公因数公式得到 $\mathbb Z/6$ 和零群。第二项是 $\mathbb Z/1$。

</div>

<div data-mb-solution="tensor-torsion-rationals-answer" data-mb-for="tensor-torsion-rationals">

**解答 11.3.** 对每个 $a\in A$ 取正整数 $n$ 使 $na=0$。任意有理数 $q$ 可写成 $n(q/n)$，所以 $a\otimes q=(na)\otimes(q/n)=0$。纯张量生成全部张量积。

</div>

## 第十二章

<div data-mb-solution="projectives-split-surjection-answer" data-mb-for="projectives-split-surjection">

**解答 12.1.** 将 $1_P$ 沿 $p$ 提升成截面 $s$。每个 $b$ 分解为 $(b-s(p(b)))+s(p(b))$，第一项在核中且分解唯一，因为对分解应用 $p$ 先确定第二项。

</div>

<div data-mb-solution="injective-integers-not-answer" data-mb-for="injective-integers-not">

**解答 12.2.** 考虑 $2\mathbb Z\to\mathbb Z$ 把 $2$ 送到 $1$ 的同态。若延伸到 $\mathbb Z$，$1$ 的像 $a$ 必满足 $2a=1$，无整数解。

</div>

<div data-mb-solution="flat-direct-sum-answer" data-mb-for="flat-direct-sum">

**解答 12.3.** 张量与直和相容，给定右模单射，张量平坦和模等于取对应的坐标单射的直和。有限支撑向量映为零时每个坐标都必须为零，故该直和映射单射。

</div>

## 第十三章

<div data-mb-solution="localization-zero-examples-answer" data-mb-for="localization-zero-examples">

**解答 13.1.** 在第一种局部化中，任意模元素都被分母集合中的 $n$ 消去，故为零。第二种只使 $2$ 可逆；将 $\mathbb Z/6$ 映到 $\mathbb Z/3$，$2$ 在后者可逆，诱导满射。若分子为 $3$ 的倍数，乘 $2$ 后在原模为零，故局部化后也为零。若分子不被 $3$ 整除，就不会被任何 $2$ 的幂消去。所得是 $\mathbb Z/3$。

</div>

<div data-mb-solution="localization-local-int-answer" data-mb-for="localization-local-int">

**解答 13.2.** 元素写成 $a/s$，且 $p\nmid s$。当 $p\nmid a$ 时可反转为 $s/a$。其余元素在 $p\mathbb Z_{(p)}$ 中，模 $p$ 给出到 $\mathbb F_p$ 的满射且核正是这个理想。它由所有非单位组成，因而唯一极大。

</div>

<div data-mb-solution="localization-scalar-to-field-answer" data-mb-for="localization-scalar-to-field">

**解答 13.3.** 可对各两项呈示张量 $k$。第一个关系的系数 $t^2$ 映到零，余核为 $k$；第二个关系的系数 $t-1$ 映到 $-1$，余核为零。

</div>

## 第十四章

<div data-mb-solution="noetherian-ideal-chain-answer" data-mb-for="noetherian-ideal-chain">

**解答 14.1.** 商环的任意递增理想链，取原像得原环的递增理想链。后者稳定，原像再取像恢复各商理想，所以前者稳定。

</div>

<div data-mb-solution="nakayama-local-generators-answer" data-mb-for="nakayama-local-generators">

**解答 14.2.** 该局部环的唯一极大理想为 $(t)$。对 $M/Rx$ 有 $(M/Rx)=t(M/Rx)$，故 Nakayama 给出 $M/Rx=0$。

</div>

<div data-mb-solution="completion-intersection-power-answer" data-mb-for="completion-intersection-power">

**解答 14.3.** 交是 $(t^{\max(n,2)})$。取 $c=2$，当 $n\ge2$ 时右侧 $I^{n-2}(N\cap I^2 M)=(t^n)$，与左侧相同。

</div>

<div data-mb-solution="completion-local-polynomial-fidelity-answer" data-mb-for="completion-local-polynomial-fidelity">

**解答 14.4.** 令 $A=k[y]_{(y)}$。在 $A[x]/(x^n)$ 中，任何 $f\notin(x,y)$ 的常数项 $f(0,y)$ 都是 $A$ 中的单位，其余项被 $x$ 整除。把常数项提出来，用有限几何级数求这个幂零扰动的逆，故 $R/(x^n)\cong A[x]/(x^n)$。逆向映射由 $A$ 的分母在 $R$ 中都可逆给出。逐层取极限得到 $A[[x]]$。$(x)$ 包含于 $R$ 的极大理想，故 $R\to A[[x]]$ 忠实平坦。若在 $k[x,y]$ 上取非零模 $k[x,y]/(x-1)$，$x$ 在该模上作用为恒等，每一层商为零。由张量与完备化的比较，它与 $k[y][[x]]$ 张量也为零。

</div>

## 第十五章

<div data-mb-solution="representations-order-two-answer" data-mb-for="representations-order-two">

**解答 15.1.** 若生成元作用为 $g$，则 $(1+g)/2$ 与 $(1-g)/2$ 互补，平方各为自己、相乘为零、和为恒等。它们的像分别由 $g$ 作用为 $1$ 与 $-1$ 的向量组成，故给出所求直和。

</div>

<div data-mb-solution="representations-modular-coinvariants-answer" data-mb-for="representations-modular-coinvariants">

**解答 15.2.** 在 $k[u]/(u^p)$ 中，固定 $g$ 等价于被 $u$ 消去，故不变量为 $ku^{p-1}$。余不变量为 $V/uV\cong k$，因为 $g-1=u$，其他 $g^j-1$ 都是 $u$ 的倍数。$p\ge2$ 使 $u^{p-1}$ 属于 $uV$，自然映射为零。

</div>

<div data-mb-solution="representations-tensor-characters-answer" data-mb-for="representations-tensor-characters">

**解答 15.3.** 选非零基向量 $v,w$，则 $v\otimes w$ 为张量线的基，$g(v\otimes w)=\chi(g)v\otimes\psi(g)w=\chi(g)\psi(g)(v\otimes w)$，故张量上的标量为两者之积。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 由二面体关系，$[s,r]=srs^{-1}r^{-1}=r^{-2}$，所以 $\langle r^2\rangle\subseteq D_{2m}'$。$\langle r^2\rangle$ 在 $r$ 的共轭下不变、在 $s$ 的共轭下取逆，故正规。在其商中 $r^2=1$，所以 $srs^{-1}=r^{-1}=r$，商的两个生成元交换，从而商交换。由 $G'$ 的最小性得反向包含。$m=2$ 时 $\langle r^2\rangle=1$，原群非平凡交换，长度为 $1$；$m>2$ 时 $\langle r^2\rangle$ 非平凡循环，下一层才为 $1$，长度为 $2$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** 直积中
$$
[(g,h),(g',h')]=([g,g'],[h,h']),
$$
所以生成子群包含于 $G'\times H'$。将第二坐标同时取成 $1$，可生成 $G'\times\{1\}$；第一坐标同时取成 $1$，可生成 $\{1\}\times H'$。二者的乘积给反向包含。重复使用这一等式，可得任意层的派生子群逐坐标计算。故所问各层是 $S_3\times S_4,\ A_3\times A_4,\ 1\times V,\ 1$，$V$ 为双对换子群，长度 $3$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 若 $G$ 可解，倒置从 $G$ 到 $1$ 的派生列，每一层的上一项是该群的派生子群、正规且商交换，于是得到所需子群链。反过来由 $H_0=1$ 开始归纳：$H_{i-1}$ 在 $H_i$ 正规，商 $H_i/H_{i-1}$ 交换，派生长度至多 $1$。命题 16.1 说明若 $H_{i-1}$ 的派生长度至多 $i-1$，则 $H_i$ 的长度至多 $i$。所以 $G=H_k$ 的长度至多 $k$，整个证明没有用到 $H_i$ 在 $G$ 中正规。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 因 $A_4$ 在 $S_4$ 正规，每个所给交换子都在 $A_4$。反过来给任意三循环 $h=(a\,b\,c)$，令 $g=(a\,b)$，则 $ghg^{-1}=(b\,a\,c)=h^{-1}$。所以 $[g,h]=h^{-2}=h$，因 $h$ 的阶为 $3$。所有三循环都在这个交换子生成子群中，故它是 $A_4$。而正文已算出 $[A_4,A_4]=V$，它只有四个元素，不含三循环。区别是前一计算允许 $g$ 是奇置换，后一计算要求两项均属 $A_4$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 在 $S_4$ 的派生列中，$A_4$ 还有两步才到 $1$，而 $S_4/A_4\simeq C_2$ 有一步，所以 $s+t=2+1=3$，等于 $S_4$ 的长度。对 $S_3\times C_2$，正规子群 $S_3\times\{1\}$ 长度仍为 $2$，商 $C_2$ 长度 $1$，但直积的派生列为 $S_3\times C_2>A_3\times\{1\}>1$，长度 $2<3$。上界是最迟须走的步数，不要求核的派生下降和商的派生下降真正错开。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** 练习 16.1 给出 $\gamma_2=\langle r^2\rangle$。对旋转 $r^k$，与任一旋转的交换子都是 $1$，与反射 $r^\ell s$ 的交换子为 $r^{-2k}$（把反射放在交换子的第一项）。故 $\gamma_3=\langle r^4\rangle$、$\gamma_4=1$。一个旋转在中心恰当 $r^{2k}=1$，无反射在中心，因为反射共轭 $r$ 为 $r^{-1}$，而 $r$ 的阶为 $8$。所以 $Z_1=\langle r^4\rangle$。商 $D_{16}/Z_1$ 是旋转阶为四的二面体群：旋转像阶四、反射像阶二且作用取逆，元素有两个各长四的旋转陪集。作同样计算知商中心由 $r^2$ 的像生成，所以 $Z_2=\langle r^2\rangle$。再取商，旋转像阶二，取逆就是保持不变，商交换，故 $Z_3=D_{16}$。幂零类为 $3$，派生长度却为 $2$，因为第一派生子群是非平凡循环群。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** 设 $x=(a,b,c)$，任取 $y=(u,v,w)$。共轭 $yxy^{-1}=[y,x]x$，由 (17.3)，$[y,x]=(0,0,ub-av)$，故前两坐标不变，第三坐标加上 $ub-av$。若 $(a,b)=(0,0)$，只有原点自己的一个共轭像，这样的中心元素有 $p$ 个。若 $(a,b)\ne(0,0)$，至少一个系数非零，可让相应的 $u$ 或 $v$ 变化使 $ub-av$ 取遍 $\mathbb F_p$，因此该共轭类大小为 $p$。总类数为 $p+(p^3-p)/p=p^2+p-1$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 若 $xZ(G)$ 生成 $G/Z(G)$，任意 $g,h$ 可写成 $g=x^az$、$h=x^bw$，其中 $z,w$ 在中心。相乘两种顺序都是 $x^{a+b}zw$，所以 $g,h$ 交换。若 $|G|=p^2$，类方程给 $|Z(G)|\ge p$，所以 $G/Z(G)$ 阶为 $1$ 或 $p$。这两个阶的群都是循环群（在素数阶情形，非单位元的阶按 Lagrange 定理只能等于 $p$），代入刚才的结论即知 $G$ 交换。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** 定理 17.2 给出 $P$ 幂零，引理 17.3 说明 $N_P(H)>H$。由 $H$ 极大只能有 $N_P(H)=P$，故 $H\triangleleft P$。商 $P/H$ 非平凡，且若它有一个非平凡真子群，取原像就在 $H$ 和 $P$ 之间，矛盾。取商中任意非单位元 $x$，其阶按 Lagrange 定理为 $p^d$（$d\ge1$）；$x^{p^{d-1}}$ 生成一个阶 $p$ 的子群。它不能是非平凡真子群，所以整个商的阶就是 $p$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** 对每个 $j$，逐坐标计算交换子给 $\gamma_j(G\times H)=\gamma_j(G)\times\gamma_j(H)$，反向的生成关系利用另一坐标取单位元，递推成立。这样的直积等于 $1$ 当且仅当两因子当层都等于 $1$，所以最初终止所对应的幂零类为两类的最大值。$D_{16}$ 类为 $3$、$U_3(\mathbb F_3)$ 类为 $2$，所以直积类为 $3$。第二层是 $\langle r^2\rangle\times Z(U_3(\mathbb F_3))\simeq C_4\times C_3$，第三层是 $\langle r^4\rangle\times1\simeq C_2\times1$。故相应因子同构于 $C_2\times C_3\simeq C_6$，其中最后同构由两个循环因子的阶互素得到。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1。** 令 $r$ 为三阶旋转元、$t$ 为一个反射元，有 $trt^{-1}=r^{-1}$ 和 $t^2=1$。商的非单位元 $\bar t$ 因此作用为 $a\mapsto-a$（核用 $r^a$ 标号）。取 $s(1)=1$、$s(\bar t)=t$，因为 $t^2=1$，截面保持乘法，所有因子集项为零。作用却不是恒等：在 $C_3$ 中 $r^{-1}\ne r$，所以这份扩张是半直积而非核、商的直积。其抽象中间群也非交换，与交换直积 $C_3\times C_2$ 不同构。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2。** 令 $x$ 生成 $C_4$，识别核的非零元为 $x^2$；取 $s(\bar1)=x$、$s(\bar0)=1$（商以加法写）。唯一可能非零的表项是 $f(\bar1,\bar1)$，它由 $x^2$ 给出，等于核中的一。中间群交换，故作用平凡；改截面时该项增加 $2c(\bar1)-c(\bar0)=0$。因此无论选 $x$ 还是 $x^3$ 作提升，因子都抹不掉。Klein 四元群取核为第一坐标 $C_2$、商为第二坐标 $C_2$，用第二坐标的嵌入作截面，则全部因子表为零，故分裂。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3。** $D_8$ 中旋转 $r$ 与反射 $t$ 满足 $trt^{-1}=r^{-1}$；$Q_8$ 中 $jij^{-1}=-i=i^{-1}$。以指数标记核，非平凡商元的作用在两边均为 $a\mapsto-a$。二面体群里 $t^2=1$，归一化表的非平凡项为零，扩张分裂。四元数群里 $j^2=-1=i^2$，表项为核中的二。换截面只会给这一项增加 $a+(-a)=0$，所以它始终非零，扩张不分裂。等价地，$i^a j$ 的平方始终为 $-1$，不能把非单位商元提升成二阶元。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4。** 原截面是同态，原因子集为零。作用平凡，式（18.4）给 $f'(p,q)=c(p)+c(q)-c(p+q)$，商指标按三计算。因此
$$
f'(\bar1,\bar1)=3,\quad
f'(\bar1,\bar2)=f'(\bar2,\bar1)=0,\quad
f'(\bar2,\bar2)=-3.
$$
输入有一项为零时仍归一化为零。这一张非零表只是直积选了不同代表的结果；用 $-c$ 换回去便抵消全部表项。判断分裂要问因子集能否改为零，不能只问当前截面是不是同态。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5。** 以 $(a,i)$ 记半直积元素，则 $(a,1)^2=(a-a,0)=(0,0)$，而 $(a,1)$ 不在核中。因此 $\{(0,0),(a,1)\}$ 都是补子群。反过来二阶补子群唯一的非单位元必投到商的一，所以都来自这份列表。核内共轭满足
$$
(b,0)(a,1)(-b,0)=(a+2b,1).
$$
所以核内共轭类正由 $C_n/2C_n$ 标号。若 $n$ 奇，乘二是双射，只有一类；若 $n$ 偶，乘二的像是偶坐标子群，恰有两类。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1。** 平凡作用下 $A^\alpha/N_\alpha(A)=\mathbb Z/5\mathbb Z$，故恰五类。对剩余类代表 $c=0,1,2,3,4$，中间群由 $y,x$ 两个可交换生成元及 $5x=cy$ 这唯一关系给出。用整可逆基变换把向量 $(-c,5)$ 化为 $(\gcd(c,5),0)$，得到 $\mathbb Z\oplus C_{\gcd(c,5)}$。因此零类分裂，中间群为 $\mathbb Z\oplus C_5$；其余四类都不分裂，但中间群均抽象同构于 $\mathbb Z$。不能把后四类识别，因为等价需在核与商上都是恒等，且它们对应不同的模五余类。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2。** $A/6A$ 的大小是 $\gcd(8,6)=2$，可取 $c=0,1$。零类分裂，关系矩阵的 $d=\gcd(8,6,0)=2$，所以因子为 $2,24$，中间群 $C_2\times C_{24}$。$c=1$ 类不分裂，$d=\gcd(8,6,1)=1$，因子为 $1,48$，中间群 $C_{48}$。中间群都交换并不保证扩张分裂。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3。** 作用取逆，$N_\alpha=0$，固定点为 $\{0,4\}$，故两类用 $c=0,4$。零类中所有核外元素（正是商生成元的提升）都平方为一，并非单位元，所以都是二阶。非零类中所有核外元素平方都等于对应核元素四的非单位元；该核元为二阶，故这些元素都是四阶。两群的核 $C_8$ 都只含一个二阶元，但零类还有八个核外的二阶元，而非零类一个也没有。两群的二阶元总数分别为九和一，不可能抽象同构。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4。** $3^2\equiv1\pmod8$，确给一个 $C_2$ 作用。$\alpha(a)=a$ 等价于 $2a=0$，故固定点群为 $\{0,4\}$；范数 $a+3a=4a$ 的像恰好也是 $\{0,4\}$。因此只有分裂类。若给定 $x^2=\iota(4)$，取 $x'=\iota(1)x$，命题 19.1 给 $(x')^2=\iota(4+4)=\iota(0)=1$，于是找到二阶提升。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5。** $T^r=0$ 且 $r\le p$，故在特征 $p$ 有 $(I+T)^p=I+T^p=I$。固定点群是 $\ker T=\mathbb F_p e_1$。在 $\mathbb F_p[z]$ 有
$$
1+z+\cdots+z^{p-1}=(z-1)^{p-1},
$$
因为两边乘 $z-1$ 都是 $z^p-1=(z-1)^p$，而多项式环可消去 $z-1$。代入 $\alpha$ 得 $N_\alpha=T^{p-1}$。若 $r<p$，它为零，商是 $\mathbb F_p e_1$，恰有 $p$ 类，其中一类分裂。若 $r=p$，它把 $e_p$ 送至 $e_1$、将其他基向量送到零，故像等于全部固定点群，商平凡，只有分裂类。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** 群交换，故交换子子群平凡，$\Phi(P)=pP\simeq C_{p^{a-1}}\times C_{p^{b-1}}$（$C_1$ 为平凡群）。商为 $\mathbb F_p^2$，最少生成元数二。$p=3,a=2,b=1$ 时 $|P|=27$、$|\Phi(P)|=3$，式（20.1）给 $3^2(3^2-1)(3^2-3)=432$ 个有序生成对，总对数 $27^2=729$，成功率 $432/729=16/27$。取样允许重复，但重复的对自然不算成功。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** $D_8$ 的元素是 $r^i,r^is$，其中 $0\le i<4$。$r^i$ 的平方在 $\langle r^2\rangle$ 内，$r^is$ 的平方为一，故 $D_8^2=\langle r^2\rangle$。模 $\langle r^2\rangle$ 后 $r,s$ 都是相互交换的二阶元，且 $[r,s]=r^2$，所以交换子子群亦是 $\langle r^2\rangle$，由定理 20.1 得 $\Phi(D_8)=\langle r^2\rangle$。商是二维 $\mathbb F_2$ 空间，三条直线的原像为 $\langle r\rangle$、$\langle r^2,s\rangle$、$\langle r^2,rs\rangle$。有序生成对共 $2^2(4-1)(4-2)=24$ 个。$s,r^2s$ 在商里的像相同，只张成一条线，不能生成。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** 利用第十七章的乘法，归纳得
$$
(a,b,c)^n=(na,nb,nc+\tbinom n2 ab)\qquad(n\ge1).
$$
归纳一步的交叉增量是 $nab$，且 $\binom{n+1}2=\binom n2+n$。若 $p$ 奇，$\binom p2$ 被 $p$ 整除，因此 $p$ 次幂均为单位元；若 $p=2$，平方为 $(0,0,ab)$，有些非平凡但都在第三坐标直线中。无论哪种情形，交换子按（17.3）生成整个第三坐标直线，所以 $\Phi=\{(0,0,c):c\in\mathbb F_p\}$。前两个标准坐标的提升 $(1,0,0),(0,1,0)$ 在商里成基，故生成原群。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** 设 $u_i=p^{i-k}$，$0\le i<d$。由 $1-\prod_i(1-u_i)\ge\max_i u_i$ 得失败率至少 $p^{d-1-k}=p^{-s-1}$。另一方面，对 $u,v\in[0,1]$ 有 $1-(1-u)(1-v)=u+v-uv\le u+v$，归纳得失败率至多 $\sum_i u_i=p^{-s}(1-p^{-d})/(p-1)$。当 $d=1$ 时积只有一个因子，两界都等于真实失败率；例如任一非平凡循环 $p$-群。$d>1$ 时至少有两个严格正的小因子，失败率严格大于最大单项且小于单项之和。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** $S_3$ 的三个换位各生成一个阶二子群。由 Lagrange 定理，含某个这样的子群的子群阶只能是二或六，故它们都是极大真子群，其中任意两个的交都平凡。因此 $\Phi(S_3)=1$。所有平方是偶置换，三循环的平方是另一个三循环，故 $S_3^2=A_3$。符号同态使 $[S_3,S_3]\subseteq A_3$，而两个不同换位的交换子是非平凡三循环，所以 $[S_3,S_3]=A_3$，乘积仍为 $A_3$。阶六不是素数幂；阶二极大子群并不正规，定理 20.1 开头把极大真子群视为指数 $p$ 的正规子群那一步不再成立。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解 21.1。** 每个自同构将循环生成元送为原生成元的 $u$ 倍，其中 $u$ 模 $p^n$ 且不被 $p$ 整除。模 $\Phi(P)=pP$ 后作用是乘 $\bar u\in\mathbb F_p^\times$。每个非零余数都能提升为这样的 $u$，所以像即 $\mathbb F_p^\times$。核中的 $u$ 恰是模 $p^n$ 的 $1+pj$，有 $p^{n-1}$ 个，故 $\rho$ 仅在 $n=1$ 时为单射。$p=2$ 时像平凡，不影响这个计数。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解 21.2。** 用 $e,f$ 记阶 $p^a,p^b$ 的标准生成元。由于 $p^b f=0$，同态的一般形式为
$$
e\mapsto u e+v f,\qquad f\mapsto p^{a-b}w e+z f,
$$
其中 $u$ 模 $p^a$，$v,w,z$ 模 $p^b$。这些选择都使 $p^a e,p^b f$ 的像为零，因而给出全部同态。商基下矩阵为 $\left(\begin{smallmatrix}\bar u&0\\\bar v&\bar z\end{smallmatrix}\right)$；原同态可逆当且仅当 $\bar u,\bar z$ 非零，理由仍是像生成商等价于生成原群。像即全部此类下三角可逆矩阵，共 $p(p-1)^2$ 个。核要求 $u\equiv1,v\equiv0,z\equiv1\pmod p$，$w$ 任取，所以其阶为 $p^{a-1}p^{b-1}p^bp^{b-1}=p^{a+3b-3}$。乘上像的阶，得到 $|\operatorname{Aut}(P)|=p^{a+3b-2}(p-1)^2$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解 21.3。** $r$ 必须送到四阶元，只有 $r,r^{-1}$ 两个选择。$s$ 的像必须与 $r$ 的像一同生成整群，所以不能在 $\langle r\rangle$ 内；四个 $r^js$ 都可用，每个平方为一并把 $r$ 取逆。因此八种赋值均满足呈示关系且生成，正好是全部自同构。商基 $(\bar r,\bar s)$ 下，$\bar r$ 不变，$\bar s$ 变成 $(j\bmod 2)\bar r+\bar s$。偶数的 $j$ 给恒等，奇数的 $j$ 给同一个非平凡变换；像阶二、核阶四。它们不是商上全部六个可逆矩阵。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解 21.4。** 由（21.3），以 $(v,t)$ 共轭将 $(w,s)$ 变成 $(w,s+\omega(v,w))$。映射 $v\mapsto[w\mapsto\omega(v,w)]$ 线性，且若两个坐标基都与 $v$ 的配对为零，则 $v=0$。所以它从二维向量空间单射到二维对偶空间，从而满射。定理 21.3 的核中每个线性函数都来自这样的内自同构，反过来也成立。第一列非零有 $p^2-1$ 种，第二列不在其直线上有 $p^2-p$ 种，故自同构总数是 $p^2(p^2-1)(p^2-p)$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解 21.5。** 固定元的商像必固定。反过来，一个固定商向量的整条陪集被 $\alpha$ 保持，大小为 $|\Phi(P)|=p^m$。在陪集内由 $\alpha$ 生成的置换轨道大小都是 $q$ 的幂；若不存在固定元，那么所有轨道至少有 $q$ 个元素，陪集大小便被 $q$ 整除，矛盾。故每个固定向量都有固定提升，得到所求等式。作为反例，令 $p$ 奇，在 $P_{\mathrm H}$ 中按（21.4）取 $M=-I$。所得自同构为 $(v,t)\mapsto(-v,t)$，阶为二，商上除零外无固定向量；但它逐点固定第三坐标组成的中心，故 $P^\alpha$ 并不平凡。

</div>

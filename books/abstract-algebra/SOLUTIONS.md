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

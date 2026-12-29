# #h-6574c10f52ad663a 共同的极值尺度列

习题 #h-8bfc0fbccc1dc14c（共同的极值尺度列）：设 $A,B$ 是各自有限维欧氏空间中的有界非空集。证明 $\ell_{A\times B}=\ell_A+\ell_B$ 当且仅当存在同一列尺度 $\delta_j\downarrow0$，使 $h_A(\delta_j)\to\ell_A$ 且 $h_B(\delta_j)\to\ell_B$。写出并证明上盒维数的对应判据。

解答 #h-89f38e2427531ceb（对应 @h-8bfc0fbccc1dc14c）：记 $P=A\times B$。若有题设的共同尺度列，由回顾 5.2，
$$
h_P(\delta_j)=h_A(\delta_j)+h_B(\delta_j)\longrightarrow\ell_A+\ell_B.
$$
全部尺度上的下极限不大于这列尺度上的极限，因此 $\ell_P\le\ell_A+\ell_B$。命题 5.4 给出反向不等式，故有等号。

反过来，若 $\ell_P=\ell_A+\ell_B$，由下极限的定义可取 $\delta_j\downarrow0$，使 $h_P(\delta_j)\to\ell_P$。具体地，每一步都能在任意小的尺度中找到 $h_P(\delta_j)<\ell_P+1/j$ 的尺度；再把尺度取得足够小，就有 $h_P(\delta_j)>\ell_P-1/j$，也可要求 $\delta_j<\delta_{j-1}/2$。对任意 $\varepsilon>0$，当 $j$ 足够大时，
$$
\ell_A-\varepsilon
\le h_A(\delta_j)
=h_P(\delta_j)-h_B(\delta_j)
\le h_P(\delta_j)-\ell_B+\varepsilon.
$$
右端趋于 $\ell_A+\varepsilon$，而 $\varepsilon$ 任意，故 $h_A(\delta_j)\to\ell_A$。交换两项的角色，得到 $h_B(\delta_j)\to\ell_B$，用的是同一列尺度。

上盒维数的判据是：$u_P=u_A+u_B$ 当且仅当存在 $\delta_j\downarrow0$，使 $h_A(\delta_j)\to u_A$、$h_B(\delta_j)\to u_B$。若有这样的尺度列，则 $h_P$ 沿它趋于 $u_A+u_B$，结合命题 5.4 的上界即得等号。反过来，若有等号，取 $h_P(\delta_j)\to u_P$ 的尺度列。对任意 $\varepsilon>0$，最终有
$$
h_P(\delta_j)-u_B-\varepsilon
\le h_A(\delta_j)\le u_A+\varepsilon.
$$
左端趋于 $u_A-\varepsilon$，故 $h_A(\delta_j)\to u_A$；用 $h_A$ 的最终上界估计 $h_B$，同样得到 $h_B(\delta_j)\to u_B$。
